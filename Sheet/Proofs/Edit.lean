import Sheet.Proofs.Update

/-!
# Edits

Taking in a batch of edits keeps the invariant and leaves every typed cell showing its latest value.
-/
namespace Sheet.Impl

/-- Queue the dirty cells of `cs`, as `want` does. -/
theorem push_all {V : Type} {st : State V} (cs : List Cell)
    (level : ∀ l, ∀ c ∈ st.waitingAt l, st.levelOf c = l) (cursor : ∀ l < st.cursor, st.waitingAt l = [])
    (bound : ∀ c, st.isDirty c = true → st.levelOf c < st.queue.size) :
    let st' := cs.foldl (fun st c => if st.dirty.getD c false then push st c else st) st
    st'.plan = st.plan ∧ st'.typed = st.typed ∧ st'.visible = st.visible ∧ st'.value = st.value ∧
      st'.dirty = st.dirty ∧ st'.need = st.need ∧ st'.queue.size = st.queue.size ∧
      (∀ l, ∀ c ∈ st'.waitingAt l, st'.levelOf c = l) ∧ (∀ l < st'.cursor, st'.waitingAt l = []) ∧
      (∀ l, ∀ c ∈ st.waitingAt l, c ∈ st'.waitingAt l) ∧
      (∀ c ∈ cs, st.isDirty c = true → c ∈ st'.waitingAt (st.levelOf c)) := by
  induction cs generalizing st with
  | nil => simp only [List.foldl_nil, true_and]; exact ⟨level, cursor, fun _ _ h => h, by simp⟩
  | cons c cs ih =>
    simp only [List.foldl_cons]
    by_cases hd : st.dirty.getD c false = true
    · simp only [hd, ite_true]
      have hsize : (push st c).queue.size = st.queue.size := by simp [push]
      have := ih (st := push st c)
        (fun l x hx => by
          rcases (mem_push st c x l).1 hx with hx | ⟨rfl, rfl, _⟩
          · exact level l x hx
          · rfl)
        (fun l hl => by
          apply List.eq_nil_iff_forall_not_mem.2
          intro x hx
          have hl : l < min st.cursor (st.levelOf c) := hl
          rcases (mem_push st c x l).1 hx with hx | ⟨_, h', _⟩
          · rw [cursor l (by omega)] at hx; simp at hx
          · omega)
        (fun x hx => by rw [hsize]; exact bound x hx)
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := this
      refine ⟨a1, a2, a3, a4, a5, a6, a7.trans hsize, a8, a9,
        fun l x hx => a10 l x ((mem_push st c x l).2 (.inl hx)), fun x hx hxd => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact a10 _ x ((mem_push st x x _).2 (.inr ⟨rfl, rfl, bound x hxd⟩))
      · exact a11 x hx hxd
    · simp only [hd]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := ih level cursor bound
      refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun x hx hxd => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hxd hd
      · exact a11 x hx hxd

theorem want_ok {V : Type} {st : State V} (cs : List Cell) (base : Cell → Nat) (hq : QueueOk st)
    (bound : ∀ c, st.isDirty c = true → st.levelOf c < st.queue.size)
    (count : ∀ c < st.need.size, st.needOf c + cs.count c = base c + demand st.plan.inputs st.need c) :
    let st' := want st cs
    st'.plan = st.plan ∧ st'.typed = st.typed ∧ st'.visible = st.visible ∧ st'.value = st.value ∧
      st'.dirty = st.dirty ∧ st'.need.size = st.need.size ∧ st'.queue.size = st.queue.size ∧ QueueOk st' ∧
      ∀ c < st.need.size, st'.needOf c = base c + demand st.plan.inputs st'.need c := by
  obtain ⟨r1, r2, r3, r4⟩ := retain_spec st.plan.inputs base cs st.need [] count
  unfold want
  rcases hr : retain st.plan.inputs cs st.need [] with ⟨need, woken⟩
  rw [hr] at r1 r2 r3 r4
  simp only at r1 r2 r3 r4 ⊢
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ :=
    push_all (st := { st with need := need }) woken hq.level hq.cursor bound
  refine ⟨a1, a2, a3, a4, a5, by rw [a6]; exact r1, a7, ⟨a8, a9, fun x hx hn => ?_⟩, fun x hx => ?_⟩
  · have hx : st.isDirty x = true := by simpa only [State.isDirty, a5] using hx
    have hn : need.getD x 0 ≠ 0 := by simpa only [State.needOf, a6] using hn
    simp only [State.levelOf, a1]
    by_cases h0 : st.needOf x = 0
    · exact a11 x ((r4 x).2 (.inr ⟨h0, hn⟩)) hx
    · exact a10 _ x (hq.waiting x hx h0)
  · simp only [State.needOf, a6]; exact r2 x hx

/-! ## One edit -/

/-- Typed cells show their latest values, except those in `changed`. -/
def Lag (st : State Value) (s : Sheet) (changed : List Cell) : Prop :=
  ∀ c v, s.typedValue c = some v → c ∉ changed → st.valueOf c = some v

theorem Base.bound {st : State Value} {s : Sheet} (h : Base st s) (c : Cell) (hc : st.isDirty c = true) :
    st.levelOf c < st.queue.size := by
  obtain ⟨f, hf⟩ := h.dirty c hc
  exact h.plan.bound c (Sheet.formulaAt_lt hf)

theorem PlanOk.same {p : Plan} {s s' : Sheet} {n : Nat} (hs : Sheet.Same s s') (h : PlanOk p s n) : PlanOk p s' n where
  inputs c := (h.inputs c).trans (hs.inputs c).symm
  users c d := by rw [hs.inputs]; exact h.users c d
  level c d hd := h.level c d (hs.inputs c ▸ hd)
  bound c hc := h.bound c (hs.size ▸ hc)

theorem editOne_ok {st : State Value} {s : Sheet} {changed : List Cell} (inv : Inv st s) (lag : Lag st s changed)
    (e : Edit Value) :
    ∃ st' changed', editOne (st, changed) e = (st', changed') ∧ Inv st' (s.edit e) ∧
      Lag st' (s.edit e) changed' ∧ st'.value = st.value ∧ st'.dirty = st.dirty := by
  have hs := Sheet.same_edit s e
  have hty := Sheet.typedValue_edit s e
  have hvis := Sheet.visible_edit s e
  cases e with
  | set c v =>
    simp only [editOne]
    simp only at hty hvis
    by_cases h : (st.typed.getD c none).isSome = true
    · rw [ite_eq_left h]
      have hc : (s.typedValue c).isSome = true := inv.typed c ▸ h
      have hcs : c < s.size := by
        rw [← inv.typed_size]
        exact Decidable.byContradiction fun hlt => by
          simp [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h
      refine ⟨_, _, rfl, ⟨⟨hs.valid inv.valid, inv.plan.same hs, hs.size ▸ inv.value_size, hs.size ▸ inv.dirty_size,
        hs.size ▸ inv.need_size, by simp [inv.typed_size, hs.size], hs.size ▸ inv.visible_size, fun x => ?_,
        fun x => (inv.visible x).trans (hvis x).symm, fun x hx => by rw [hs.formula]; exact inv.dirty x hx,
        fun x hx => inv.count x (hs.size ▸ hx), ⟨inv.queue.level, inv.queue.cursor, inv.queue.waiting⟩⟩,
        fun x f hf hx => inv.fresh x f (hs.formula x ▸ hf) hx⟩, fun x w hx hxc => ?_, rfl, rfl⟩
      · rw [getD_setIfInBounds, hty, inv.typed_size, inv.typed]
        by_cases hxc : c = x
        · subst hxc; simp [hc, hcs]
        · simp [hxc, Ne.symm hxc]
      · simp only [List.mem_cons, not_or] at hxc
        rw [hty] at hx
        simp only [Ne.symm hxc.1, false_and, ite_false] at hx
        exact lag x w hx hxc.2
    · rw [ite_eq_right h]
      have hc : ∀ x, (s.edit (.set c v)).typedValue x = s.typedValue x := fun x => by
        rw [hty]
        by_cases hxc : c = x
        · subst hxc; rw [inv.typed] at h; simp [h]
        · simp [hxc]
      exact ⟨_, _, rfl, ⟨⟨hs.valid inv.valid, inv.plan.same hs, hs.size ▸ inv.value_size, hs.size ▸ inv.dirty_size,
        hs.size ▸ inv.need_size, hs.size ▸ inv.typed_size, hs.size ▸ inv.visible_size,
        fun x => (inv.typed x).trans (hc x).symm,
        fun x => (inv.visible x).trans (hvis x).symm, fun x hx => by rw [hs.formula]; exact inv.dirty x hx,
        fun x hx => inv.count x (hs.size ▸ hx), inv.queue⟩,
        fun x f hf hx => inv.fresh x f (hs.formula x ▸ hf) hx⟩, fun x w hx hxc => lag x w (hc x ▸ hx) hxc, rfl, rfl⟩
  | «show» c =>
    simp only [editOne]
    simp only at hty hvis
    by_cases h : st.visible.getD c true = true
    · rw [ite_eq_left h]
      have hv : ∀ x, s.Visible x ∨ (c = x ∧ x < s.size) ↔ s.Visible x := fun x => by
        refine ⟨fun h' => h'.elim id fun ⟨h1, h2⟩ => ?_, .inl⟩
        subst h1
        rw [← inv.visible]
        rw [← inv.visible_size] at h2
        simpa [h2] using h
      exact ⟨_, _, rfl, ⟨⟨hs.valid inv.valid, inv.plan.same hs, hs.size ▸ inv.value_size, hs.size ▸ inv.dirty_size,
        hs.size ▸ inv.need_size, hs.size ▸ inv.typed_size, hs.size ▸ inv.visible_size,
        fun x => (inv.typed x).trans (hty x).symm,
        fun x => (inv.visible x).trans ((hv x).symm.trans (hvis x).symm),
        fun x hx => by rw [hs.formula]; exact inv.dirty x hx,
        fun x hx => inv.count x (hs.size ▸ hx), inv.queue⟩,
        fun x f hf hx => inv.fresh x f (hs.formula x ▸ hf) hx⟩, fun x w hx hxc => lag x w (hty x ▸ hx) hxc, rfl, rfl⟩
    · rw [ite_eq_right h]
      have hc : c < st.visible.size := Decidable.byContradiction fun hlt => by
        simp [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h
      have hfalse : st.visible.getD c false = false := by simpa [hc] using h
      have hset : ∀ x, (st.visible.setIfInBounds c true).getD x false = true ↔
          st.visible.getD x false = true ∨ x = c := fun x => by
        rw [getD_setIfInBounds]; by_cases hxc : x = c <;> simp [hxc, hc]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
        want_ok (st := { st with visible := st.visible.setIfInBounds c true }) [c]
          (fun x => if (st.visible.setIfInBounds c true).getD x false = true then 1 else 0)
          ⟨inv.queue.level, inv.queue.cursor, inv.queue.waiting⟩ inv.bound (fun x hx => by
            have := inv.count x (inv.need_size ▸ hx)
            simp only [hset, State.needOf, List.count_singleton] at this ⊢
            by_cases hxc : x = c
            · subst hxc; rw [this, hfalse]; simp; omega
            · simp only [hxc, or_false, Ne.symm hxc, beq_iff_eq, ite_false]; rw [this]; rfl)
      refine ⟨_, _, rfl, ⟨⟨hs.valid inv.valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, a8⟩, ?_⟩, ?_, a4, a5⟩
      · rw [a1, a7]; exact inv.plan.same hs
      · rw [a4]; exact hs.size ▸ inv.value_size
      · rw [a5]; exact hs.size ▸ inv.dirty_size
      · rw [a6]; exact hs.size ▸ inv.need_size
      · rw [a2]; exact hs.size ▸ inv.typed_size
      · rw [a3]; simp [inv.visible_size, hs.size]
      · intro x; rw [a2]; exact (inv.typed x).trans (hty x).symm
      · intro x
        rw [a3, hset, hvis, inv.visible]
        rw [inv.visible_size] at hc
        exact or_congr_right ⟨fun h => ⟨h.symm, h ▸ hc⟩, fun h => h.1.symm⟩
      · intro x hx; rw [hs.formula]; exact inv.dirty x (by simpa only [State.isDirty, a5] using hx)
      · intro x hx
        have := a9 x (by rw [inv.need_size]; exact hs.size ▸ hx)
        rw [this, a1, a3]
      · intro x f hf hx
        have := inv.fresh x f (hs.formula x ▸ hf) (by simpa only [State.isDirty, a5] using hx)
        have e : ∀ y, State.valueOf (want { st with visible := st.visible.setIfInBounds c true } [c]) y = st.valueOf y :=
          fun y => by simp only [State.valueOf, a4]
        have e' : State.shown (want { st with visible := st.visible.setIfInBounds c true } [c]) = st.shown := by
          funext y; simp only [State.shown, e]
        rw [e, e']; exact this
      · intro x w hx hxc
        simp only [State.valueOf, a4]
        exact lag x w (hty x ▸ hx) hxc
  | hide c =>
    simp only [editOne]
    simp only at hty hvis
    by_cases h : st.visible.getD c false = true
    · rw [ite_eq_left h]
      have hc : c < st.visible.size := Decidable.byContradiction fun hlt => by
        simp [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h
      have hset : ∀ x, (st.visible.setIfInBounds c false).getD x false = true ↔
          st.visible.getD x false = true ∧ x ≠ c := fun x => by
        rw [getD_setIfInBounds]; by_cases hxc : x = c <;> simp [hxc, hc]
      obtain ⟨r1, r2, r3⟩ := release_spec st.plan.inputs
        (fun x => if (st.visible.setIfInBounds c false).getD x false = true then 1 else 0) [c] st.need
        (fun x hx => by
          have := inv.count x (inv.need_size ▸ hx)
          simp only [hset, State.needOf, List.count_singleton] at this ⊢
          by_cases hxc : x = c
          · subst hxc; rw [this, h]; simp; omega
          · simp only [hxc, ne_eq, not_false_eq_true, and_true, Ne.symm hxc, beq_iff_eq, ite_false]; rw [this]; rfl)
      refine ⟨_, _, rfl, ⟨⟨hs.valid inv.valid, inv.plan.same hs, hs.size ▸ inv.value_size, hs.size ▸ inv.dirty_size,
        by simp only [r1, inv.need_size, hs.size], hs.size ▸ inv.typed_size, by simp [inv.visible_size, hs.size],
        fun x => (inv.typed x).trans (hty x).symm, fun x => ?_,
        fun x hx => by rw [hs.formula]; exact inv.dirty x hx,
        fun x hx => r2 x (inv.need_size ▸ hs.size ▸ hx),
        ⟨inv.queue.level, inv.queue.cursor, fun x hx hn => inv.queue.waiting x hx (r3 x hn)⟩⟩,
        fun x f hf hx => inv.fresh x f (hs.formula x ▸ hf) hx⟩, fun x w hx hxc => lag x w (hty x ▸ hx) hxc, rfl, rfl⟩
      rw [hset, hvis, inv.visible]
      exact and_congr_right fun _ => ne_comm
    · rw [ite_eq_right h]
      have hv : ∀ x, s.Visible x ∧ c ≠ x ↔ s.Visible x := fun x =>
        ⟨And.left, fun hx => ⟨hx, by rintro rfl; exact h ((inv.visible c).2 hx)⟩⟩
      exact ⟨_, _, rfl, ⟨⟨hs.valid inv.valid, inv.plan.same hs, hs.size ▸ inv.value_size, hs.size ▸ inv.dirty_size,
        hs.size ▸ inv.need_size, hs.size ▸ inv.typed_size, hs.size ▸ inv.visible_size,
        fun x => (inv.typed x).trans (hty x).symm,
        fun x => (inv.visible x).trans ((hv x).symm.trans (hvis x).symm),
        fun x hx => by rw [hs.formula]; exact inv.dirty x hx,
        fun x hx => inv.count x (hs.size ▸ hx), inv.queue⟩,
        fun x f hf hx => inv.fresh x f (hs.formula x ▸ hf) hx⟩, fun x w hx hxc => lag x w (hty x ▸ hx) hxc, rfl, rfl⟩

theorem editAll_ok {st : State Value} {s : Sheet} {changed : List Cell} (inv : Inv st s) (lag : Lag st s changed)
    (es : List (Edit Value)) :
    ∃ st' changed', es.foldl editOne (st, changed) = (st', changed') ∧ Inv st' (es.foldl Sheet.edit s) ∧
      Lag st' (es.foldl Sheet.edit s) changed' ∧ st'.value = st.value ∧ st'.dirty = st.dirty := by
  induction es generalizing st s changed with
  | nil => exact ⟨st, changed, rfl, inv, lag, rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨st₁, ch₁, h1, h2, h3, h4, h5⟩ := editOne_ok inv lag e
    obtain ⟨st₂, ch₂, g1, g2, g3, g4, g5⟩ := ih h2 h3
    exact ⟨st₂, ch₂, by rw [List.foldl_cons, h1, g1], g2, g3, g4.trans h4, g5.trans h5⟩

/-! ## Showing the typed values -/

theorem flush_ok {s : Sheet} {old : Cell → Option Value} {was : Cell → Bool} (changed : List Cell) {st : State Value}
    (inv : Inv st s) (lag : Lag st s changed) (de : Delta s old was st [])
    (cur : ∀ d, old d ≠ st.valueOf d → st.valueOf d = s.typedValue d) :
    let st' := changed.foldl flush st
    Inv st' s ∧ Flushed st' s ∧ Delta s old was st' [] := by
  induction changed generalizing st with
  | nil => exact ⟨inv, fun c v h => lag c v h (by simp), de⟩
  | cons c changed ih =>
    simp only [List.foldl_cons]
    cases htyped : s.typedValue c with
    | none =>
      have e : flush st c = st := by simp only [flush, inv.typed, htyped]
      rw [e]
      refine ih inv (fun x v hx hxc => lag x v hx ?_) de cur
      simp only [List.mem_cons, not_or]
      exact ⟨by rintro rfl; simp [htyped] at hx, hxc⟩
    | some v =>
      have e : flush st c = assign st c v := by simp only [flush, inv.typed, htyped]
      rw [e]
      have hc : c < s.size := by
        unfold Sheet.typedValue at htyped
        split at htyped
        · next heq => exact (Array.getElem?_eq_some_iff.1 heq).1
        · simp at htyped
      have hf : s.formulaAt c = none := by
        rcases s.kinds hc with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact h
        · simp [htyped] at h
      have inv' := assign_inv inv.toBase hc v (fun f h => by simp [hf] at h) fun x f _ h1 h2 => inv.fresh x f h1 h2
      obtain ⟨_, _, _, _, _, _, _, _, a9, a10, _⟩ :=
        assign_ok inv.plan inv.queue inv.dirty_size (inv.value_size ▸ hc) v
      -- either `c` still has its old value, or it already shows `v`
      have hcur : old c = st.valueOf c ∨ st.valueOf c = some v :=
        (Decidable.em _).imp_right fun h => (cur c h).trans htyped
      refine ih inv' (fun x w hx hxc => ?_) ⟨by simp, fun x _ => ?_, fun d hd => ?_⟩ fun d hd => ?_
      · rw [a9]
        split
        · subst_vars; rw [← htyped, hx]
        · next h => exact lag x w hx (by simp [h, hxc])
      · rw [a10, de.dirty x (by simp)]
        simp only [a9]
        grind
      · by_cases hdc : d = c
        · subst hdc; exact .inl hf
        · rw [a9] at hd; simp only [hdc, ite_false] at hd; exact de.moved d hd
      · rw [a9] at hd ⊢
        split
        · subst_vars; exact htyped.symm
        · next h => simp only [h, ite_false] at hd; exact cur d hd

theorem edit_ok {st : State Value} {s : Sheet} (inv : Inv st s) (fl : Flushed st s) (es : List (Edit Value)) :
    let st' := edit st es
    Inv st' (es.foldl Sheet.edit s) ∧ Flushed st' (es.foldl Sheet.edit s) ∧
      Delta (es.foldl Sheet.edit s) st.valueOf st.isDirty st' [] := by
  obtain ⟨st₁, changed, h1, h2, h3, h4, h5⟩ := editAll_ok inv (changed := []) (fun c v h _ => fl c v h) es
  have hval : ∀ x, st₁.valueOf x = st.valueOf x := fun x => by simp only [State.valueOf, h4]
  have hdirty : ∀ x, st₁.isDirty x = st.isDirty x := fun x => by simp only [State.isDirty, h5]
  simp only [edit, h1]
  exact flush_ok changed h2 h3 ⟨by simp, fun x _ => by simp [hval, hdirty], fun d hd => by simp [hval] at hd⟩
    fun d hd => by simp [hval] at hd

end Sheet.Impl
