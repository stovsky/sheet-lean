import Sheet.Proofs.Need

/-!
# The queue

The queue holds every cell that is dirty and needed, each at its own level, and nothing sits below
the cursor. `scan` therefore finds a waiting cell of the lowest level.
-/
namespace Sheet.Impl

variable {V : Type}

abbrev State.valueOf (st : State V) (c : Cell) : Option V := st.value.getD c none
abbrev State.isDirty (st : State V) (c : Cell) : Bool := st.dirty.getD c false
abbrev State.needOf (st : State V) (c : Cell) : Nat := st.need.getD c 0
abbrev State.levelOf (st : State V) (c : Cell) : Nat := st.plan.level.getD c 0
abbrev State.waitingAt (st : State V) (l : Nat) : List Cell := st.queue.getD l []

structure QueueOk (st : State V) : Prop where
  level : ∀ l, ∀ c ∈ st.waitingAt l, st.levelOf c = l
  cursor : ∀ l < st.cursor, st.waitingAt l = []
  waiting : ∀ c, st.isDirty c = true → st.needOf c ≠ 0 → c ∈ st.waitingAt (st.levelOf c)

theorem getD_setIfInBounds {α : Type} (a : Array α) (i j : Nat) (x d : α) :
    (a.setIfInBounds i x).getD j d = if j = i ∧ i < a.size then x else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]; grind

theorem getD_modify {α : Type} (a : Array α) (i j : Nat) (f : α → α) (d : α) :
    (a.modify i f).getD j d = if j = i ∧ i < a.size then f (a.getD j d) else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]; grind

/-! ## Adding cells -/

theorem mem_push (st : State V) (c x : Cell) (l : Nat) :
    x ∈ (push st c).waitingAt l ↔ x ∈ st.waitingAt l ∨ (x = c ∧ l = st.levelOf c ∧ l < st.queue.size) := by
  simp only [push, State.waitingAt, State.levelOf, getD_modify]; grind

theorem push_ok {st : State V} (c : Cell) (h : QueueOk st) : QueueOk (push st c) where
  level l x hx := by
    rcases (mem_push st c x l).1 hx with hx | ⟨rfl, rfl, _⟩
    · exact h.level l x hx
    · rfl
  cursor l hl := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro x hx
    have hl : l < min st.cursor (st.levelOf c) := hl
    rcases (mem_push st c x l).1 hx with hx | ⟨_, h', _⟩
    · rw [h.cursor l (by omega)] at hx; simp at hx
    · omega
  waiting x hx hn := (mem_push st c x _).2 (.inl (h.waiting x hx hn))

/-- What marking the cells in `cs` dirty does. -/
theorem touch_all {st : State V} (cs : List Cell) (h : QueueOk st)
    (hc : ∀ c ∈ cs, c < st.dirty.size ∧ st.levelOf c < st.queue.size) :
    let st' := cs.foldl touch st
    QueueOk st' ∧ st'.plan = st.plan ∧ st'.typed = st.typed ∧ st'.visible = st.visible ∧
      st'.value = st.value ∧ st'.need = st.need ∧ st'.queue.size = st.queue.size ∧
      st'.dirty.size = st.dirty.size ∧ (∀ x, st'.isDirty x = (st.isDirty x || cs.contains x)) ∧
      (∀ k, k ≤ st.cursor → (∀ c ∈ cs, k ≤ st.levelOf c) → k ≤ st'.cursor) := by
  induction cs generalizing st with
  | nil => simp [h]
  | cons c cs ih =>
    have ⟨hc1, hc2⟩ := hc c (by simp)
    have step : QueueOk (touch st c) ∧ (touch st c).plan = st.plan ∧ (touch st c).typed = st.typed ∧
        (touch st c).visible = st.visible ∧ (touch st c).value = st.value ∧ (touch st c).need = st.need ∧
        (touch st c).queue.size = st.queue.size ∧ (touch st c).dirty.size = st.dirty.size ∧
        (∀ x, (touch st c).isDirty x = (st.isDirty x || x == c)) ∧
        (∀ k, k ≤ st.cursor → k ≤ st.levelOf c → k ≤ (touch st c).cursor) := by
      have mark (x : Cell) : (st.dirty.setIfInBounds c true).getD x false = (st.isDirty x || x == c) := by
        rw [getD_setIfInBounds]; simp only [State.isDirty]; grind
      unfold touch
      by_cases hd : st.dirty.getD c true = true
      · rw [ite_eq_left hd]
        refine ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x => ?_, fun k hk _ => hk⟩
        have : st.isDirty c = true := by
          simpa [State.isDirty, Array.getD_eq_getD_getElem?, hc1] using hd
        by_cases hx : x = c <;> simp_all
      · rw [ite_eq_right hd]
        by_cases hn : st.need.getD c 0 = 0
        · rw [ite_eq_left hn]
          refine ⟨⟨h.level, h.cursor, fun x hx hnx => ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, by simp, mark, fun k hk _ => hk⟩
          have hx : (st.isDirty x || x == c) = true := by rw [← mark]; exact hx
          have : x ≠ c := by rintro rfl; exact hnx hn
          exact h.waiting x (by simpa [this] using hx) hnx
        · rw [ite_eq_right hn]
          refine ⟨⟨fun l x hx => ?_, fun l hl => ?_, fun x hx hnx => ?_⟩, rfl, rfl, rfl, rfl, rfl, ?_, by simp [push],
            mark, fun k h1 h2 => ?_⟩
          · exact (push_ok c h).level l x hx
          · exact (push_ok c h).cursor l hl
          · have hx : (st.isDirty x || x == c) = true := by rw [← mark]; exact hx
            refine (mem_push st c x _).2 ?_
            by_cases hxc : x = c
            · subst hxc; exact .inr ⟨rfl, rfl, hc2⟩
            · exact .inl (h.waiting x (by simpa [hxc] using hx) hnx)
          · simp [push]
          · exact Nat.le_min.2 ⟨h1, h2⟩
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := step
    have := ih s1 (by
      intro x hx
      have := hc x (by simp [hx])
      simpa only [s8, s7, State.levelOf, s2] using this)
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := this
    refine ⟨t1, t2.trans s2, t3.trans s3, t4.trans s4, t5.trans s5, t6.trans s6, t7.trans s7, t8.trans s8,
      fun x => ?_, fun k hk hl => t10 k (s10 k hk (hl c (by simp))) fun x hx => ?_⟩
    · rw [List.foldl_cons, t9, s9, List.contains_cons, Bool.or_assoc]
    · simpa only [State.levelOf, s2] using hl x (by simp [hx])

/-! ## Taking cells out -/

theorem scan_spec (dirty : Array Bool) (need : Array Nat) (queue : Array (List Cell)) (cursor : Nat)
    (h : ∀ l < cursor, queue.getD l [] = []) :
    let r := scan dirty need queue cursor
    r.2.1.size = queue.size ∧ cursor ≤ r.2.2 ∧ (∀ l < r.2.2, r.2.1.getD l [] = []) ∧
      (∀ l, ∀ x ∈ r.2.1.getD l [], x ∈ queue.getD l []) ∧
      (∀ c, r.1 = some c → dirty.getD c false = true ∧ need.getD c 0 ≠ 0 ∧ c ∈ queue.getD r.2.2 []) ∧
      (∀ l, ∀ x ∈ queue.getD l [], dirty.getD x false = true → need.getD x 0 ≠ 0 →
        r.1 = some x ∨ x ∈ r.2.1.getD l []) ∧
      (r.1 = none → ∀ l, r.2.1.getD l [] = []) := by
  fun_induction scan dirty need queue cursor with
  | case1 queue cursor hc hq ih =>
    have := ih fun l hl => by
      by_cases hl' : l = cursor
      · subst hl'; simp [hc, hq]
      · exact h l (by omega)
    grind
  | case2 queue cursor hc c cs hq hd =>
    simp only [Bool.and_eq_true, bne_iff_ne] at hd
    refine ⟨by simp, by simp, fun l hl => ?_, fun l x hx => ?_, ?_, fun l x hx h1 h2 => ?_, by simp⟩
    · simp only at hl ⊢; rw [getD_set]; simp [Nat.ne_of_lt hl]; simpa using h l hl
    · simp only [getD_set] at hx
      split at hx
      · subst_vars; simp [hc, hq, hx]
      · exact hx
    · intro x hx; obtain rfl : c = x := by simpa using hx
      exact ⟨hd.1, hd.2, by simp [hc, hq]⟩
    · simp only [getD_set]
      split
      · subst_vars; simp [hc, hq] at hx; grind
      · exact .inr hx
  | case3 queue cursor hc c cs hq hd ih =>
    simp only [Bool.and_eq_true, bne_iff_ne] at hd
    have hs : ∀ l, (queue.set cursor cs).getD l [] = if l = cursor then cs else queue.getD l [] :=
      fun l => getD_set ..
    have hcur : queue.getD cursor [] = c :: cs := by simp [hc, hq]
    have := ih fun l hl => by rw [hs]; simp [Nat.ne_of_lt hl]; simpa using h l hl
    obtain ⟨a, b, c', d, e, f, g⟩ := this
    refine ⟨by simpa using a, b, c', fun l x hx => ?_, fun x hx => ?_, fun l x hx h1 h2 => ?_, g⟩
    · have := d l x hx
      rw [hs] at this
      split at this
      · subst_vars; rw [hcur]; simp [this]
      · exact this
    · obtain ⟨e1, e2, e3⟩ := e x hx
      refine ⟨e1, e2, ?_⟩
      rw [hs] at e3
      split at e3
      · next hl => rw [hl, hcur]; simp [e3]
      · exact e3
    · refine f l x ?_ h1 h2
      rw [hs]
      split
      · subst_vars
        rw [hcur] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd ⟨h1, h2⟩ hd
        · exact hx
      · exact hx
  | case4 queue cursor hc =>
    have hnil : ∀ l, queue.getD l [] = [] := fun l => by
      by_cases hl : l < cursor
      · exact h l hl
      · simp [Array.getElem?_eq_none (Nat.le_trans (Nat.le_of_not_lt hc) (Nat.le_of_not_lt hl))]
    simp [hnil]

theorem next_ok {st : State V} (h : QueueOk st) :
    let r := next st
    r.2.plan = st.plan ∧ r.2.typed = st.typed ∧ r.2.visible = st.visible ∧ r.2.value = st.value ∧
      r.2.dirty = st.dirty ∧ r.2.need = st.need ∧ r.2.queue.size = st.queue.size ∧ st.cursor ≤ r.2.cursor ∧
      (r.1 = none → QueueOk r.2 ∧ ∀ c, st.isDirty c = true → st.needOf c = 0) ∧
      (∀ c, r.1 = some c → st.isDirty c = true ∧ st.needOf c ≠ 0 ∧ st.levelOf c = r.2.cursor ∧
        QueueOk { r.2 with dirty := st.dirty.setIfInBounds c false }) := by
  obtain ⟨a, b, c, d, e, f, g⟩ := scan_spec st.dirty st.need st.queue st.cursor h.cursor
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, a, b, fun hn => ⟨⟨?_, ?_, ?_⟩, ?_⟩, fun x hx => ?_⟩
  · exact fun l x hx => h.level l x (d l x hx)
  · exact c
  · intro x h1 h2
    rcases f _ x (h.waiting x h1 h2) h1 h2 with h' | h'
    · rw [show (scan st.dirty st.need st.queue st.cursor).1 = none from hn] at h'; simp at h'
    · exact h'
  · intro x h1
    refine Decidable.byContradiction fun h2 => ?_
    rcases f _ x (h.waiting x h1 h2) h1 h2 with h' | h'
    · rw [show (scan st.dirty st.need st.queue st.cursor).1 = none from hn] at h'; simp at h'
    · rw [g hn] at h'; simp at h'
  · obtain ⟨e1, e2, e3⟩ := e x hx
    refine ⟨e1, e2, h.level _ x e3, ⟨fun l y hy => h.level l y (d l y hy), c, fun y h1 h2 => ?_⟩⟩
    have h1 : (st.dirty.setIfInBounds x false).getD y false = true := h1
    rw [getD_setIfInBounds] at h1
    have hyx : y ≠ x := by
      rintro rfl
      have : y < st.dirty.size := Decidable.byContradiction fun hlt => by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at e1; simp at e1
      simp [this] at h1
    simp only [hyx, false_and, ite_false] at h1
    rcases f _ y (h.waiting y h1 h2) h1 h2 with h' | h'
    · rw [show (scan st.dirty st.need st.queue st.cursor).1 = some x from hx] at h'
      exact absurd (Option.some.inj h').symm hyx
    · exact h'

end Sheet.Impl
