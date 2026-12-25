import Sheet.Facts

/-!
# Do the definitions mean what they say?

A proof about a wrong definition is worth nothing. These are checks on `Sheet/Spec.lean` itself.
-/
namespace Sheet

/-- In the right answer, every cell equals its own formula applied to the other right answers. -/
theorem scratch_correct {s : Sheet} (h : s.Valid) {c : Cell} (hc : c < s.size) :
    s.scratch[c]? = some (s.compute c fun d => s.scratch.getD d default) :=
  h.scratch_eq hc

/-- And it is the only answer like that. -/
theorem scratch_unique {s : Sheet} (h : s.Valid) (v : Cell → Value)
    (hv : ∀ c, c < s.size → v c = s.compute c v) {c : Cell} (hc : c < s.size) :
    s.scratch[c]? = some (v c) := by
  have := h.eq_scratch (fun _ => True) (fun _ _ _ _ => trivial) (fun c => some (v c))
    (fun c _ hc => by simpa using hv c hc) c trivial hc
  exact this.symm

/-- Edits never make a valid sheet invalid, so the claims cover every sequence of edits. -/
theorem valid_after {s : Sheet} (h : s.Valid) (updates : Nat → List (Edit Value)) (k : Nat) :
    (s.after updates k).Valid :=
  (Sheet.same_after s updates k).valid h

/-- An engine that recomputes everything every time is not `Correct`: after an update with no edits,
none of the cells computed just before may be computed again. -/
theorem Correct.idle {E : Engine} (h : Correct E) {s : Sheet} {x : Session E}
    (hx : Session.start E s = some x) (updates : Nat → List (Edit Value)) (k : Nat) (hk : updates k = [])
    {c : Cell} (hc : c ∈ (x.after updates k).recomputed) : c ∉ (x.after updates (k + 1)).recomputed := by
  intro hc'
  obtain ⟨d, _, i, h1, h2, hne⟩ := h.changed s x hx updates k (k + 1) (by omega) c hc hc'
  obtain rfl : i = k + 1 := by omega
  exact hne (by simp [Sheet.after, hk])

/-- If nothing is visible, nothing is computed. -/
theorem Correct.all_hidden {E : Engine} (h : Correct E) {s : Sheet} {x : Session E}
    (hx : Session.start E s = some x) (updates : Nat → List (Edit Value)) (k : Nat)
    (hv : ∀ c, ¬ (s.after updates k).Visible c) : (x.after updates k).recomputed = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun c hc => ?_
  obtain ⟨v, hv', _⟩ := h.needed s x hx updates k c hc
  exact hv v hv'

/-! ## Some sheets -/

private def shown (c : Content Value Formula) : Entry Value Formula := { content := c, visible := true }

/-- `A1 = 2`, `A2 = A1 * A1`, `A3 = A1 + A2` -/
private def small : Sheet :=
  #[shown (.typed (.num 2)), shown (.formula (.op .mul (.cell 0) (.cell 0))), shown (.formula (.op .add (.cell 0) (.cell 1)))]

/-- `Valid` is possible. -/
theorem small_valid : small.Valid where
  exist := by
    intro c d hd
    match c with
    | 0 => simp [small, Sheet.inputs, shown] at hd
    | 1 => simp [small, Sheet.inputs, shown, Formula.mentions] at hd; subst hd; decide
    | 2 => simp [small, Sheet.inputs, shown, Formula.mentions] at hd; rcases hd with rfl | rfl <;> decide
    | c + 3 => simp [small, Sheet.inputs] at hd
  acyclic := Sheet.acyclic_of_rank id (by
    intro c d hd
    match c with
    | 0 => simp [small, Sheet.inputs, shown] at hd
    | 1 => simp [small, Sheet.inputs, shown, Formula.mentions] at hd; subst hd; decide
    | 2 => simp [small, Sheet.inputs, shown, Formula.mentions] at hd; rcases hd with rfl | rfl <;> decide
    | c + 3 => simp [small, Sheet.inputs] at hd)

example : small.scratch = #[.num 2, .num 4, .num 6] := by decide +kernel

/-- A cell that uses itself is not valid. -/
example : ¬ Sheet.Valid #[shown (.formula (.op .add (.cell 0) (.num 1)))] := fun h =>
  h.acyclic 0 (.direct (by simp [Sheet.inputs, shown, Formula.mentions]))

/-- Nor are two cells that use each other. -/
example : ¬ Sheet.Valid #[shown (.formula (.cell 1)), shown (.formula (.cell 0))] := fun h =>
  h.acyclic 0 (.through (d := 1) (by simp [Sheet.inputs, shown, Formula.mentions])
    (.direct (by simp [Sheet.inputs, shown, Formula.mentions])))

/-- Nor is a formula that mentions a cell that doesn't exist. -/
example : ¬ Sheet.Valid #[shown (.formula (.cell 7))] := fun h =>
  absurd (h.exist 0 7 (by simp [Sheet.inputs, shown, Formula.mentions])) (by simp)

/-! ## Some formulas -/

private def worth (f : Formula) : Value := f.eval fun c => #[Value.num 7, .num (-7), .err .divByZero, .num 2].getD c default

example : worth (.op .div (.cell 0) (.cell 3)) = .num 3 := by decide
/-- Division rounds down, not toward zero. -/
example : worth (.op .div (.cell 1) (.cell 3)) = .num (-4) := by decide
example : worth (.op .div (.cell 0) (.num 0)) = .err .divByZero := by decide
example : worth (.op .add (.cell 0) (.cell 2)) = .err .divByZero := by decide
example : worth (.ifError (.cell 2) (.num 5)) = .num 5 := by decide
/-- Only the chosen side of an IF counts, so an error on the other side does no harm. -/
example : worth (.cond (.op .lt (.cell 1) (.cell 0)) (.num 1) (.cell 2)) = .num 1 := by decide
example : worth (.across .add 0 [1, 3, 3]) = .num 4 := by decide
example : worth (.across .max 1 [3, 0]) = .num 7 := by decide

end Sheet
