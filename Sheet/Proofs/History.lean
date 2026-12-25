import Sheet.Proofs.Load

/-!
# Any number of updates

Each update starts where the last one ended, so the facts about one update chain together.
-/
namespace Sheet.Impl

/-- After an update, every needed cell holds the right answer. -/
theorem Done.right {s : Sheet} {old : Cell → Option Value} {was : Cell → Bool} {st : State Value} {log : List Cell}
    (h : Done s old was st log) {c : Cell} (hn : st.needOf c ≠ 0) (hc : c < s.size) :
    st.valueOf c = s.scratch[c]? := by
  refine h.inv.valid.eq_scratch (fun c => st.needOf c ≠ 0) (fun c hc d hd => h.inv.need_of_input hc hd)
    st.valueOf (fun c hn hc => ?_) c hn hc
  rcases s.kinds hc with ⟨v, hv, _⟩ | ⟨f, hf, _⟩
  · rw [h.flushed c v hv, Sheet.compute_typed hv]
  · have : st.isDirty c = false := by
      cases hd : st.isDirty c with
      | false => rfl
      | true => exact absurd (h.finished c hd) hn
    rw [h.inv.fresh c f hf this, Sheet.compute_formula hf]

/-- A cell whose value changed during the update holds the right answer. -/
theorem Done.right_of_moved {s : Sheet} {old : Cell → Option Value} {was : Cell → Bool} {st : State Value}
    {log : List Cell} (h : Done s old was st log) {d : Cell} (hd : d < s.size) (hm : old d ≠ st.valueOf d) :
    st.valueOf d = s.scratch[d]? := by
  rcases h.delta.moved d hm with hf | hl
  · rcases s.kinds hd with ⟨v, hv, _⟩ | ⟨f, hf', _⟩
    · rw [h.flushed d v hv, h.inv.valid.scratch_eq hd, Sheet.compute_typed hv]
    · simp [hf] at hf'
  · exact h.right (h.need d hl) hd

/-! ## The session after `k` updates -/

section
variable {s : Sheet} {x : Session engine} (hx : Session.start engine s = some x) (updates : Nat → List (Edit Value))
include hx

theorem start_done : ∃ old was, x.loaded = s ∧ Done s old was x.state x.recomputed := by
  simp only [Session.start, Option.map_eq_some_iff] at hx
  obtain ⟨st, hst, rfl⟩ := hx
  obtain ⟨_, hl⟩ := (load_ok s).1 st hst
  obtain ⟨st', log', h1, h2⟩ := settle_ok (Sheet.Same.refl s) (old := st.valueOf) (was := st.isDirty) s.size st []
    hl.inv hl.flushed ⟨by simp, by simp, by simp⟩ (by simp) (by simp) (by simp) (by simp) (by simp)
  exact ⟨st.valueOf, st.isDirty, rfl, by simp only [Session.settled, h1]; exact h2⟩

theorem after_done (k : Nat) : (x.after updates k).loaded = s ∧
    (∃ old was, Done (s.after updates k) old was (x.after updates k).state (x.after updates k).recomputed) ∧
    ∀ i, i + 1 = k → Done (s.after updates k) (State.valueOf (x.after updates i).state)
      (State.isDirty (x.after updates i).state) (x.after updates k).state (x.after updates k).recomputed := by
  induction k with
  | zero =>
    obtain ⟨old, was, h1, h2⟩ := start_done hx
    exact ⟨h1, ⟨old, was, h2⟩, by simp⟩
  | succ k ih =>
    obtain ⟨h1, ⟨old, was, h2⟩, _⟩ := ih
    have hsize : (s.after updates (k + 1)).size = s.size := (Sheet.same_after s updates (k + 1)).size
    obtain ⟨e1, e2, e3⟩ := edit_ok h2.inv h2.flushed (updates k)
    obtain ⟨st', log', g1, g2⟩ := settle_ok (Sheet.same_after s updates (k + 1)) s.size _ [] e1 e2 e3
      (by simp) (by simp) (by simp) (by simp) (by simpa using hsize.symm)
    have : Done (s.after updates (k + 1)) (State.valueOf (x.after updates k).state)
        (State.isDirty (x.after updates k).state) (x.after updates (k + 1)).state
        (x.after updates (k + 1)).recomputed := by
      simp only [Session.after, Session.update, Session.settled, h1]
      rw [show settle engine s s.size (engine.edit (x.after updates k).state (updates k)) [] = (st', log') from g1]
      exact g2
    exact ⟨h1, ⟨_, _, this⟩, fun i hi => by cases hi; exact this⟩

/-- Cell `c` was last computed in update `j`. If it is still clean after update `k`, its inputs still
have the values they had then. If it is dirty, one of them has changed. -/
theorem since_last (k : Nat) : ∀ c j, j ≤ k → c ∈ (x.after updates j).recomputed →
    (∀ i, j < i → i ≤ k → c ∉ (x.after updates i).recomputed) →
    (State.isDirty (x.after updates k).state c = false → ∀ d ∈ s.inputs c,
      State.valueOf (x.after updates k).state d = (s.after updates j).scratch[d]?) ∧
    (State.isDirty (x.after updates k).state c = true → ∃ d ∈ s.inputs c, ∃ i, j < i ∧ i ≤ k ∧
      (s.after updates i).scratch[d]? ≠ (s.after updates j).scratch[d]?) := by
  -- the easy case: `c` was computed just now
  have now : ∀ k c, c ∈ (x.after updates k).recomputed →
      State.isDirty (x.after updates k).state c = false ∧ ∀ d ∈ s.inputs c,
        State.valueOf (x.after updates k).state d = (s.after updates k).scratch[d]? := by
    intro k c hc
    obtain ⟨_, ⟨old, was, hd⟩, _⟩ := after_done hx updates k
    refine ⟨(hd.delta.computed c hc).1, fun d hdc => ?_⟩
    have hdc' : d ∈ (s.after updates k).inputs c := by rw [(Sheet.same_after s updates k).inputs]; exact hdc
    exact hd.right (hd.inv.need_of_input (hd.need c hc) hdc') (hd.inv.valid.exist c d hdc')
  induction k with
  | zero =>
    intro c j hj hc _
    obtain rfl : j = 0 := by omega
    have ⟨h1, h2⟩ := now 0 c hc
    exact ⟨fun _ => h2, fun h => by rw [h1] at h; simp at h⟩
  | succ k ih =>
    intro c j hj hc hlast
    by_cases hjk : j = k + 1
    · subst hjk
      have ⟨h1, h2⟩ := now (k + 1) c hc
      exact ⟨fun _ => h2, fun h => by rw [h1] at h; simp at h⟩
    · have hcl := hlast (k + 1) (by omega) (by omega)
      have hd := (after_done hx updates (k + 1)).2.2 k rfl
      have ⟨ih1, ih2⟩ := ih c j (by omega) hc fun i h1 h2 => hlast i h1 (by omega)
      have hiff := hd.delta.dirty c hcl
      rw [(Sheet.same_after s updates (k + 1)).inputs] at hiff
      refine ⟨fun h d hdc => ?_, fun h => ?_⟩
      · rw [h] at hiff
        simp only [Bool.false_eq_true, false_iff, not_or, not_exists, not_and, Decidable.not_not] at hiff
        rw [← hiff.2 d hdc]
        exact ih1 (by simpa using hiff.1) d hdc
      · cases hw : State.isDirty (x.after updates k).state c with
        | true =>
          obtain ⟨d, h1, i, h2, h3, h4⟩ := ih2 hw
          exact ⟨d, h1, i, h2, by omega, h4⟩
        | false =>
          rcases hiff.1 h with h | ⟨d, h1, h2⟩
          · rw [hw] at h; simp at h
          · refine ⟨d, h1, k + 1, by omega, by omega, ?_⟩
            have hds : d < (s.after updates (k + 1)).size :=
              hd.inv.valid.exist c d (by rw [(Sheet.same_after s updates (k + 1)).inputs]; exact h1)
            rw [← hd.right_of_moved hds h2, ← ih1 hw d h1]
            exact Ne.symm h2

theorem changed_between (k : Nat) : ∀ j, j < k → ∀ c ∈ (x.after updates j).recomputed,
    c ∈ (x.after updates k).recomputed → ∃ d ∈ s.inputs c, ∃ i, j < i ∧ i ≤ k ∧
      (s.after updates i).scratch[d]? ≠ (s.after updates j).scratch[d]? := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro j hj c hcj hck
    by_cases hmid : ∃ m, j < m ∧ m < k ∧ c ∈ (x.after updates m).recomputed
    · obtain ⟨m, h1, h2, h3⟩ := hmid
      obtain ⟨d, g1, i, g2, g3, g4⟩ := ih m h2 j h1 c hcj h3
      exact ⟨d, g1, i, g2, by omega, g4⟩
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have ⟨h1, h2⟩ := since_last hx updates k c j (by omega) hcj fun i g1 g2 g3 => hmid ⟨i, g1, by omega, g3⟩
      have hd := (after_done hx updates (k + 1)).2.2 k rfl
      cases hw : State.isDirty (x.after updates k).state c with
      | true =>
        obtain ⟨d, g1, i, g2, g3, g4⟩ := h2 hw
        exact ⟨d, g1, i, g2, by omega, g4⟩
      | false =>
        rcases (hd.delta.computed c hck).2 with h | ⟨d, g1, g2⟩
        · rw [hw] at h; simp at h
        · have hds := hd.inv.valid.exist c d g1
          rw [(Sheet.same_after s updates (k + 1)).inputs] at g1
          refine ⟨d, g1, k + 1, by omega, by omega, ?_⟩
          rw [← hd.right_of_moved hds g2, ← h1 hw d g1]
          exact Ne.symm g2

end

theorem engine_correct : Correct engine where
  loads s := by
    constructor
    · rintro ⟨x, hx⟩
      simp only [Session.start, Option.map_eq_some_iff] at hx
      obtain ⟨st, hst, _⟩ := hx
      exact ((load_ok s).1 st hst).1
    · intro h
      obtain ⟨st, hst⟩ := (load_ok s).2 h
      exact ⟨_, by simp only [Session.start]; rw [hst]; rfl⟩
  never_stale s x hx updates k c hc := by
    obtain ⟨_, ⟨old, was, hd⟩, _⟩ := after_done hx updates k
    have hlt : c < (s.after updates k).size := by
      obtain ⟨e, he, _⟩ := hc; exact (Array.getElem?_eq_some_iff.1 he).1
    exact hd.right (hd.inv.need_of_visible hc) hlt
  once s x hx updates k := by
    obtain ⟨_, ⟨old, was, hd⟩, _⟩ := after_done hx updates k
    exact hd.nodup
  needed s x hx updates k c hc := by
    obtain ⟨_, ⟨old, was, hd⟩, _⟩ := after_done hx updates k
    exact hd.inv.needed (hd.need c hc)
  changed s x hx updates j k hjk c hcj hck := changed_between hx updates k j hjk c hcj hck

end Sheet.Impl
