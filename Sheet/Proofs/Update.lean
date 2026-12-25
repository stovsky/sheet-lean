import Sheet.Proofs.Queue

/-!
# One update

`Inv st s` ties the engine's state to the sheet `s` it stands for. `Delta` compares the state now
with the state when the update began. `settle_ok` puts them together: after an update nothing is
left to do, and everything that was computed had a reason.
-/
namespace Sheet.Impl

structure PlanOk (p : Plan) (s : Sheet) (levels : Nat) : Prop where
  inputs : ∀ c, p.inputs.getD c [] = s.inputs c
  users : ∀ c d, c ∈ p.users.getD d [] ↔ d ∈ s.inputs c
  level : ∀ c, ∀ d ∈ s.inputs c, p.level.getD d 0 < p.level.getD c 0
  bound : ∀ c < s.size, p.level.getD c 0 < levels

/-- The value the engine holds for a cell, as `settle` reads it. -/
abbrev State.shown (st : State Value) (c : Cell) : Value := (st.valueOf c).getD default

/-- Everything about the state except whether the values are right. -/
structure Base (st : State Value) (s : Sheet) : Prop where
  valid : s.Valid
  plan : PlanOk st.plan s st.queue.size
  value_size : st.value.size = s.size
  dirty_size : st.dirty.size = s.size
  need_size : st.need.size = s.size
  typed_size : st.typed.size = s.size
  visible_size : st.visible.size = s.size
  typed : ∀ c, st.typed.getD c none = s.typedValue c
  visible : ∀ c, st.visible.getD c false = true ↔ s.Visible c
  dirty : ∀ c, st.isDirty c = true → ∃ f, s.formulaAt c = some f
  count : ∀ c < s.size, st.needOf c =
    (if st.visible.getD c false = true then 1 else 0) + demand st.plan.inputs st.need c
  queue : QueueOk st

structure Inv (st : State Value) (s : Sheet) : Prop extends Base st s where
  /-- A clean formula cell holds the value of its formula. -/
  fresh : ∀ c f, s.formulaAt c = some f → st.isDirty c = false → st.valueOf c = some (f.eval st.shown)

/-- Typed cells show their typed values. -/
def Flushed (st : State Value) (s : Sheet) : Prop :=
  ∀ c v, s.typedValue c = some v → st.valueOf c = some v

/-! ## A positive count means needed -/

theorem Base.needed {st : State Value} {s : Sheet} (h : Base st s) {c : Cell} (hc : st.needOf c ≠ 0) :
    s.Needed c := by
  suffices ∀ n c, s.size - s.rank c ≤ n → st.needOf c ≠ 0 → s.Needed c from this _ c (Nat.le_refl _) hc
  have lt : ∀ c, st.needOf c ≠ 0 → c < s.size := fun c hc => Decidable.byContradiction fun hlt => by
    simp [State.needOf, Array.getElem?_eq_none (h.need_size ▸ Nat.le_of_not_lt hlt)] at hc
  intro n
  induction n with
  | zero => intro c hn hc; have := h.valid.rank_lt_size (lt c hc); omega
  | succ n ih =>
    intro c hn hc
    by_cases hv : st.visible.getD c false = true
    · exact ⟨c, (h.visible c).1 hv, .inl rfl⟩
    · have hcount := h.count c (lt c hc)
      rw [ite_eq_right hv] at hcount
      have hpos : 0 < demand st.plan.inputs st.need c := by omega
      obtain ⟨p, hp, hpos⟩ := exists_of_sumTo_pos (n := st.need.size)
        (f := fun p => if st.need.getD p 0 = 0 then 0 else (st.plan.inputs.getD p []).count c)
        hpos
      have hpn : st.needOf p ≠ 0 := by intro h0; simp [State.needOf] at h0; simp [h0] at hpos
      have hmem : c ∈ s.inputs p := by
        rw [← h.plan.inputs]
        simp only [show st.need.getD p 0 ≠ 0 from hpn, ite_false] at hpos
        exact List.count_pos_iff.1 hpos
      have := h.valid.rank_lt hmem
      obtain ⟨v, hv, hvp⟩ := ih p (by have := h.valid.rank_lt_size (lt p hpn); omega) hpn
      refine ⟨v, hv, .inr ?_⟩
      rcases hvp with rfl | hvp
      · exact .direct hmem
      · exact hvp.trans (.direct hmem)

theorem Base.need_of_visible {st : State Value} {s : Sheet} (h : Base st s) {c : Cell} (hc : s.Visible c) :
    st.needOf c ≠ 0 := by
  have hv := (h.visible c).2 hc
  obtain ⟨e, he, _⟩ := hc
  rw [h.count c (Array.getElem?_eq_some_iff.1 he).1]
  simp [hv]

theorem Base.need_of_input {st : State Value} {s : Sheet} (h : Base st s) {c d : Cell}
    (hc : st.needOf c ≠ 0) (hd : d ∈ s.inputs c) : st.needOf d ≠ 0 := by
  rw [h.count d (h.valid.exist c d hd)]
  have := le_sumTo (n := st.need.size)
    (fun p => if st.need.getD p 0 = 0 then 0 else (st.plan.inputs.getD p []).count d)
    (p := c) (h.need_size ▸ Sheet.lt_size_of_mem_inputs hd)
  simp only [show st.need.getD c 0 ≠ 0 from hc, ite_false] at this
  have := List.count_pos_iff.2 (h.plan.inputs c ▸ hd)
  simp only [demand]; omega

/-! ## Assigning a value -/

theorem assign_ok {st : State Value} {s : Sheet} (hp : PlanOk st.plan s st.queue.size) (hq : QueueOk st)
    (hd : st.dirty.size = s.size) {c : Cell} (hc : c < st.value.size) (v : Value) :
    let st' := assign st c v
    QueueOk st' ∧ st'.plan = st.plan ∧ st'.typed = st.typed ∧ st'.visible = st.visible ∧
      st'.need = st.need ∧ st'.queue.size = st.queue.size ∧ st'.dirty.size = st.dirty.size ∧
      st'.value.size = st.value.size ∧
      (∀ x, st'.valueOf x = if x = c then some v else st.valueOf x) ∧
      (∀ x, st'.isDirty x = true ↔ st.isDirty x = true ∨ (st.valueOf c ≠ some v ∧ c ∈ s.inputs x)) ∧
      (∀ k, k ≤ st.cursor → k ≤ st.levelOf c → k ≤ st'.cursor) := by
  unfold assign
  by_cases h : st.value.getD c none = some v
  · rw [ite_eq_left h]
    refine ⟨hq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x => ?_, fun x => ?_, fun k hk _ => hk⟩
    · split
      · subst_vars; exact h
      · rfl
    · simp [show st.valueOf c = some v from h]
  · rw [ite_eq_right h]
    have := touch_all (st := { st with value := st.value.setIfInBounds c (some v) }) (st.plan.users.getD c [])
      ⟨hq.level, hq.cursor, hq.waiting⟩ (fun x hx => by
        have := Sheet.lt_size_of_mem_inputs ((hp.users x c).1 hx)
        exact ⟨hd ▸ this, hp.bound x this⟩)
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := this
    refine ⟨t1, t2, t3, t4, t6, t7, t8, by rw [t5]; simp, fun x => ?_, fun x => ?_, fun k h1 h2 => ?_⟩
    · simp only [State.valueOf, t5, getD_setIfInBounds, hc, and_true]
    · rw [t9]
      simp only [Bool.or_eq_true, List.contains_iff_mem, hp.users]
      exact ⟨fun h' => h'.imp_right fun hx => ⟨h, hx⟩, fun h' => h'.imp_right And.right⟩
    · exact t10 k h1 fun x hx => Nat.le_trans h2 (Nat.le_of_lt (hp.level x c ((hp.users x c).1 hx)))

/-! ## What changed during an update -/

/-- `old` and `was` are the values and dirty marks when the update began, and `log` lists the cells
computed since. -/
structure Delta (s : Sheet) (old : Cell → Option Value) (was : Cell → Bool) (st : State Value)
    (log : List Cell) : Prop where
  computed : ∀ c ∈ log, st.isDirty c = false ∧
    (was c = true ∨ ∃ d ∈ s.inputs c, old d ≠ st.valueOf d)
  dirty : ∀ c ∉ log, st.isDirty c = true ↔ was c = true ∨ ∃ d ∈ s.inputs c, old d ≠ st.valueOf d
  moved : ∀ d, old d ≠ st.valueOf d → s.formulaAt d = none ∨ d ∈ log

theorem exists_formula {s : Sheet} {c d : Cell} (h : d ∈ s.inputs c) :
    ∃ f, s.formulaAt c = some f ∧ d ∈ f.mentions := by
  rw [Sheet.inputs_eq] at h
  cases hf : s.formulaAt c with
  | none => simp [hf] at h
  | some f => exact ⟨f, rfl, by simpa [hf] using h⟩

theorem mentions_eq {s : Sheet} {c : Cell} {f : Formula} (h : s.formulaAt c = some f) :
    f.mentions = s.inputs c := by simp [Sheet.inputs_eq, h]

theorem not_self {s : Sheet} (h : s.Valid) (c : Cell) : c ∉ s.inputs c := fun hc => h.acyclic c (.direct hc)

/-- Assigning keeps the invariant, if the new value of a formula cell is the value of its formula. -/
theorem assign_inv {st : State Value} {s : Sheet} (b : Base st s) {c : Cell} (hc : c < s.size) (v : Value)
    (hv : ∀ f, s.formulaAt c = some f → v = f.eval st.shown)
    (fresh : ∀ x f, x ≠ c → s.formulaAt x = some f → st.isDirty x = false →
      st.valueOf x = some (f.eval st.shown)) : Inv (assign st c v) s := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _⟩ :=
    assign_ok b.plan b.queue b.dirty_size (b.value_size ▸ hc) v
  refine { valid := b.valid, plan := ?_, value_size := a8.trans b.value_size, dirty_size := a7.trans b.dirty_size,
           need_size := ?_, typed_size := ?_, visible_size := ?_, typed := ?_, visible := ?_, dirty := ?_,
           count := ?_, queue := a1, fresh := ?_ }
  · rw [a2, a6]; exact b.plan
  · rw [a5]; exact b.need_size
  · rw [a3]; exact b.typed_size
  · rw [a4]; exact b.visible_size
  · rw [a3]; exact b.typed
  · rw [a4]; exact b.visible
  · intro x hx
    rcases (a10 x).1 hx with hx | ⟨_, hx⟩
    · exact b.dirty x hx
    · obtain ⟨f, hf, _⟩ := exists_formula hx; exact ⟨f, hf⟩
  · intro x hx
    simp only [State.needOf, a2, a4, a5]; exact b.count x hx
  · intro x f hf hx
    have hclean : ¬ (st.isDirty x = true ∨ (st.valueOf c ≠ some v ∧ c ∈ s.inputs x)) := by
      rw [← a10, hx]; simp
    have key : f.eval (assign st c v).shown = f.eval st.shown := by
      refine Formula.eval_congr f fun d hd => ?_
      rw [mentions_eq hf] at hd
      simp only [State.shown, a9]
      split
      · next h =>
        subst h
        have : st.valueOf d = some v := Decidable.byContradiction fun h => hclean (.inr ⟨h, hd⟩)
        simp only [this]
      · rfl
    rw [key, a9]
    split
    · next h => rw [hv f (h ▸ hf)]
    · next h => exact fresh x f h hf (by simpa using fun h' => hclean (.inl h'))

/-! ## The loop -/

/-- The state after an update, compared with the values and dirty marks before it. -/
structure Done (s : Sheet) (old : Cell → Option Value) (was : Cell → Bool) (st : State Value)
    (log : List Cell) : Prop where
  inv : Inv st s
  flushed : Flushed st s
  delta : Delta s old was st log
  nodup : log.Nodup
  need : ∀ c ∈ log, st.needOf c ≠ 0
  finished : ∀ c, st.isDirty c = true → st.needOf c = 0

theorem settle_none {s₀ : Sheet} {limit : Nat} {st st₁ : State Value} {log : List Cell}
    (h : next st = (none, st₁)) : settle engine s₀ (limit + 1) st log = (st₁, log) := by
  simp only [settle, h]

theorem settle_some {s₀ : Sheet} {limit : Nat} {st st₁ : State Value} {log : List Cell} {c : Cell}
    (h : next st = (some c, st₁)) : settle engine s₀ (limit + 1) st log =
      settle engine s₀ limit (store st₁ c (s₀.compute c st₁.shown)) (c :: log) := by
  simp only [settle, h]; rfl

theorem settle_ok {s₀ s : Sheet} (hs : Sheet.Same s₀ s) {old : Cell → Option Value} {was : Cell → Bool}
    (limit : Nat) (st : State Value) (log : List Cell) (inv : Inv st s) (fl : Flushed st s)
    (de : Delta s old was st log) (nodup : log.Nodup) (need : ∀ c ∈ log, st.needOf c ≠ 0)
    (cells : ∀ c ∈ log, c < s.size) (low : ∀ c ∈ log, st.levelOf c ≤ st.cursor)
    (enough : limit + log.length = s.size) :
    ∃ st' log', settle engine s₀ limit st log = (st', log') ∧ Done s old was st' log' := by
  induction limit generalizing st log with
  | zero =>
    refine ⟨st, log, rfl, inv, fl, de, nodup, need, fun c hc => ?_⟩
    obtain ⟨f, hf⟩ := inv.dirty c hc
    have := Sheet.mem_of_nodup_length nodup cells (by omega) (Sheet.formulaAt_lt hf)
    have := (de.computed c this).1
    rw [this] at hc; simp at hc
  | succ limit ih =>
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := next_ok inv.queue
    rcases hr : next st with ⟨_ | c, st₁⟩
    · -- nothing left to do
      refine ⟨st₁, log, settle_none hr, ?_⟩
      rw [hr] at n1 n2 n3 n4 n5 n6 n7 n9
      simp only at n1 n2 n3 n4 n5 n6 n7 n9 ⊢
      obtain ⟨hq, hdone⟩ := n9 trivial
      have hval : ∀ x, st₁.valueOf x = st.valueOf x := fun x => by simp only [State.valueOf, n4]
      have hshown : st₁.shown = st.shown := by funext x; simp only [State.shown, hval]
      have hdirty : ∀ x, st₁.isDirty x = st.isDirty x := fun x => by simp only [State.isDirty, n5]
      have hneed : ∀ x, st₁.needOf x = st.needOf x := fun x => by simp only [State.needOf, n6]
      refine ⟨⟨⟨inv.valid, n1 ▸ n7 ▸ inv.plan, n4 ▸ inv.value_size, n5 ▸ inv.dirty_size, n6 ▸ inv.need_size,
        n2 ▸ inv.typed_size, n3 ▸ inv.visible_size, n2 ▸ inv.typed, n3 ▸ inv.visible, fun x hx => inv.dirty x (hdirty x ▸ hx), ?_, hq⟩, ?_⟩,
        fun x v hx => (hval x).trans (fl x v hx), ⟨?_, ?_, ?_⟩, nodup, fun x hx => hneed x ▸ need x hx, ?_⟩
      · intro x hx; simp only [State.needOf, n1, n3, n6]; exact inv.count x hx
      · intro x f hf hx; rw [hdirty] at hx
        rw [hval, hshown]; exact inv.fresh x f hf hx
      · simp only [hdirty, hval]; exact de.computed
      · simp only [hdirty, hval]; exact de.dirty
      · simp only [hval]; exact de.moved
      · intro x hx; exact (hneed x).trans (hdone x (hdirty x ▸ hx))
    · -- compute `c`
      rw [settle_some hr]
      rw [hr] at n1 n2 n3 n4 n5 n6 n7 n8 n10
      simp only at n1 n2 n3 n4 n5 n6 n7 n8 n10 ⊢
      obtain ⟨hd, hn, hl, hq⟩ := n10 c rfl
      obtain ⟨f, hf⟩ := inv.dirty c hd
      have hc := Sheet.formulaAt_lt hf
      have hclog : c ∉ log := fun h => by have := (de.computed c h).1; simp [hd] at this
      have hold : old c = st.valueOf c := Decidable.byContradiction fun h => by
        rcases de.moved c h with h | h
        · simp [hf] at h
        · exact hclog h
      -- the state with `c` marked clean, but before its value is stored
      let st₂ : State Value := { st₁ with dirty := st₁.dirty.setIfInBounds c false }
      have hq₂ : QueueOk st₂ := by
        have : st₂ = { st₁ with dirty := st.dirty.setIfInBounds c false } := by simp only [st₂, n5]
        rw [this]; exact hq
      have hval : ∀ x, st₂.valueOf x = st.valueOf x := fun x => by simp only [st₂, State.valueOf, n4]
      have hshown : st₂.shown = st.shown := by funext x; simp only [State.shown, hval]
      have hneed : ∀ x, st₂.needOf x = st.needOf x := fun x => by simp only [st₂, State.needOf, n6]
      have hlevel : ∀ x, st₂.levelOf x = st.levelOf x := fun x => by simp only [st₂, State.levelOf, n1]
      have hdirty : ∀ x, st₂.isDirty x = if x = c then false else st.isDirty x := by
        intro x
        simp only [st₂, State.isDirty, n5, getD_setIfInBounds, inv.dirty_size, hc, and_true]
      have hbase : Base st₂ s :=
        ⟨inv.valid, n1 ▸ n7 ▸ inv.plan, n4 ▸ inv.value_size, by simp [st₂, n5, inv.dirty_size], n6 ▸ inv.need_size,
          n2 ▸ inv.typed_size, n3 ▸ inv.visible_size, n2 ▸ inv.typed, n3 ▸ inv.visible,
          fun x hx => inv.dirty x (by rw [hdirty] at hx; split at hx; simp at hx; exact hx),
          fun x hx => by simp only [st₂, State.needOf, n1, n3, n6]; exact inv.count x hx, hq₂⟩
      have hv : s₀.compute c st₁.shown = f.eval st₂.shown := Sheet.compute_formula (hs.formula c ▸ hf) _
      generalize s₀.compute c st₁.shown = v at hv ⊢
      rw [show store st₁ c v = assign st₂ c v from rfl]
      have inv' : Inv (assign st₂ c v) s := by
        refine assign_inv hbase hc v (fun g hg => by rw [hf] at hg; cases hg; exact hv) fun x g hx hg hxd => ?_
        rw [hdirty] at hxd
        simp only [hx, ite_false] at hxd
        rw [hval, hshown]; exact inv.fresh x g hg hxd
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ :=
        assign_ok hbase.plan hbase.queue hbase.dirty_size (hbase.value_size ▸ hc) v
      simp only [hval] at a9 a10
      -- a computed cell never uses `c`, because `c` has the higher level
      have hlogc : ∀ x ∈ log, c ∉ s.inputs x := fun x hx hcx => by
        have := inv.plan.level x c hcx
        have := low x hx
        have : st.levelOf c < st.levelOf x := by assumption
        omega
      have hvalne : ∀ x d, d ∈ s.inputs x → d ≠ c → (assign st₂ c v).valueOf d = st.valueOf d := by
        intro x d _ hdc; rw [a9]; simp [hdc]
      refine ih (assign st₂ c v) (c :: log) inv' ?_ ⟨?_, ?_, ?_⟩ (List.nodup_cons.2 ⟨hclog, nodup⟩) ?_ ?_ ?_
        (by simp only [List.length_cons]; omega)
      · intro x w hx
        rw [a9]
        have : x ≠ c := by
          rintro rfl
          rcases s.kinds hc with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp_all
        simp only [this, ite_false]; exact fl x w hx
      · intro x hx
        by_cases hxc : x = c
        · subst hxc
          have hself := not_self inv.valid x
          refine ⟨?_, ?_⟩
          · have := (not_congr (a10 x)).2 (by rw [hdirty]; simp [hself])
            simpa using this
          · refine ((de.dirty x hclog).1 hd).imp_right fun ⟨d, h1, h2⟩ => ⟨d, h1, ?_⟩
            rw [hvalne x d h1 (by rintro rfl; exact hself h1)]; exact h2
        · have hxl : x ∈ log := by simpa [hxc] using hx
          obtain ⟨h1, h2⟩ := de.computed x hxl
          refine ⟨?_, h2.imp_right fun ⟨d, h3, h4⟩ => ⟨d, h3, ?_⟩⟩
          · have := (not_congr (a10 x)).2 (by rw [hdirty]; simp [hxc, h1, hlogc x hxl])
            simpa using this
          · rw [hvalne x d h3 (by rintro rfl; exact hlogc x hxl h3)]; exact h4
      · intro x hx
        simp only [List.mem_cons, not_or] at hx
        rw [a10, hdirty]
        simp only [hx.1, ite_false, de.dirty x hx.2, a9, hold.symm]
        grind
      · intro d hd'
        rw [a9] at hd'
        by_cases hdc : d = c
        · simp [hdc]
        · simp only [hdc, ite_false] at hd'
          exact (de.moved d hd').imp_right fun h => by simp [h]
      · intro x hx
        simp only [State.needOf, a5]
        show st₂.needOf x ≠ 0
        rw [hneed]
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hn
        · exact need x hx
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hc
        · exact cells x hx
      · have hcur : st.levelOf c ≤ (assign st₂ c v).cursor :=
          a11 _ (by show st.levelOf c ≤ st₁.cursor; omega) (by rw [hlevel]; exact Nat.le_refl _)
        intro x hx
        simp only [State.levelOf, a2]
        show st₂.levelOf x ≤ _
        rw [hlevel]
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hcur
        · have := low x hx; omega

end Sheet.Impl
