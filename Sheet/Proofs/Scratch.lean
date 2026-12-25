import Sheet.Spec

/-!
# Facts about sheets

Nothing here mentions the engine. The main results: in a valid sheet every cell can be given a rank
above the ranks of its inputs, and `scratch` makes every cell equal to its own formula.
-/
namespace Sheet

/-! ## Formulas read only the cells they mention -/

theorem foldl_congr_mem {α β : Type} {f g : β → α → β} (l : List α) (b : β)
    (h : ∀ a ∈ l, ∀ b, f b a = g b a) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, h a (by simp)]
    exact ih _ fun a ha => h a (by simp [ha])

theorem Formula.eval_congr (f : Formula) {r r' : Cell → Value} (h : ∀ d ∈ f.mentions, r d = r' d) :
    f.eval r = f.eval r' := by
  induction f with
  | num => rfl
  | cell c => exact h c (by simp [mentions])
  | op o a b iha ihb =>
    simp only [eval, iha fun d hd => h d (by simp [mentions, hd]), ihb fun d hd => h d (by simp [mentions, hd])]
  | cond t a b iht iha ihb =>
    simp only [eval, iht fun d hd => h d (by simp [mentions, hd]), iha fun d hd => h d (by simp [mentions, hd]),
      ihb fun d hd => h d (by simp [mentions, hd])]
  | ifError a b iha ihb =>
    simp only [eval, iha fun d hd => h d (by simp [mentions, hd]), ihb fun d hd => h d (by simp [mentions, hd])]
  | across o c cs =>
    simp only [eval, h c (by simp [mentions])]
    exact foldl_congr_mem _ _ fun d hd b => by rw [h d (by simp [mentions, hd])]

namespace Sheet

theorem compute_congr (s : Sheet) (c : Cell) {r r' : Cell → Value} (h : ∀ d ∈ s.inputs c, r d = r' d) :
    s.compute c r = s.compute c r' := by
  unfold compute inputs at *
  split at h
  · next heq => simpa [heq] using Formula.eval_congr _ h
  · split <;> simp_all

theorem lt_size_of_mem_inputs {s : Sheet} {c d : Cell} (h : d ∈ s.inputs c) : c < s.size := by
  unfold inputs at h
  split at h
  · next heq => exact (Array.getElem?_eq_some_iff.1 heq).1
  · simp at h

/-! ## Ranks -/

theorem DependsOn.trans {s : Sheet} {a b c : Cell} (h : s.DependsOn a b) (h' : s.DependsOn b c) :
    s.DependsOn a c := by
  induction h with
  | direct h => exact .through h h'
  | through h _ ih => exact .through h (ih h')

open Classical in
/-- The number of cells that `c` depends on. -/
noncomputable def rank (s : Sheet) (c : Cell) : Nat :=
  (List.range s.size).countP fun d => s.DependsOn c d

theorem countP_lt {α : Type} {p q : α → Bool} {l : List α} (h : ∀ a ∈ l, p a → q a) {a : α} (ha : a ∈ l)
    (hp : p a = false) (hq : q a = true) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    have hle : l.countP p ≤ l.countP q := List.countP_mono_left fun x hx => h x (by simp [hx])
    simp only [List.countP_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [hp, hq]; omega
    · have := ih (fun x hx => h x (by simp [hx])) ha
      have := h b (by simp)
      cases hb : p b <;> simp_all <;> omega

theorem Valid.rank_lt {s : Sheet} (h : s.Valid) {c d : Cell} (hd : d ∈ s.inputs c) : s.rank d < s.rank c := by
  classical
  refine countP_lt (a := d) ?_ (by simpa using h.exist c d hd) ?_ ?_
  · intro e _ he
    simp only [decide_eq_true_eq] at he ⊢
    exact .through hd he
  · simpa using h.acyclic d
  · simpa using DependsOn.direct hd

theorem Valid.rank_lt_size {s : Sheet} (h : s.Valid) {c : Cell} (hc : c < s.size) : s.rank c < s.size := by
  classical
  have := countP_lt (p := fun d => decide (s.DependsOn c d)) (q := fun _ => true) (l := List.range s.size)
    (by simp) (a := c) (by simpa using hc) (by simpa using h.acyclic c) rfl
  simpa [rank] using this

/-- If cells can be ranked, no cell depends on itself. -/
theorem acyclic_of_rank {s : Sheet} (r : Cell → Nat) (h : ∀ c, ∀ d ∈ s.inputs c, r d < r c) (c : Cell) :
    ¬ s.DependsOn c c := by
  have key : ∀ a b, s.DependsOn a b → r b < r a := by
    intro a b hab
    induction hab with
    | direct hd => exact h _ _ hd
    | through hd _ ih => exact Nat.lt_trans ih (h _ _ hd)
  exact fun hc => Nat.lt_irrefl _ (key c c hc)

/-! ## Recomputing from scratch -/

@[simp] theorem size_sweep (s : Sheet) (v : Array Value) : (s.sweep v).size = s.size := by simp [sweep]

theorem sweep_getElem? (s : Sheet) (v : Array Value) (c : Cell) :
    (s.sweep v)[c]? = if c < s.size then some (s.compute c fun d => v.getD d default) else none := by
  simp only [sweep, Array.getElem?_map, Array.getElem?_range]
  split <;> simp

theorem size_scratch (s : Sheet) : s.scratch.size = s.size := by
  unfold scratch
  cases h : s.size with
  | zero => simp [Nat.repeat]
  | succ n => simp [Nat.repeat, h]

/-- After more passes than its rank, a cell no longer changes. -/
theorem Valid.repeat_stable {s : Sheet} (h : s.Valid) (n m : Nat) :
    ∀ c, s.rank c < n → s.rank c < m → (Nat.repeat s.sweep n #[])[c]? = (Nat.repeat s.sweep m #[])[c]? := by
  induction n generalizing m with
  | zero => intro c hc; omega
  | succ n ih =>
    intro c hc hm
    cases m with
    | zero => omega
    | succ m =>
      simp only [Nat.repeat, sweep_getElem?]
      split
      case isFalse => rfl
      congr 1
      apply compute_congr
      intro d hd
      have := h.rank_lt hd
      simp [Array.getD_eq_getD_getElem?, ih m d (by omega) (by omega)]

/-- **Every cell equals its own formula.** -/
theorem Valid.scratch_eq {s : Sheet} (h : s.Valid) {c : Cell} (hc : c < s.size) :
    s.scratch[c]? = some (s.compute c fun d => s.scratch.getD d default) := by
  have := h.rank_lt_size hc
  have h1 := h.repeat_stable s.size (s.size + 1) c this (by omega)
  unfold scratch
  rw [h1]
  simp only [Nat.repeat, sweep_getElem?, hc, ite_true]

/-- Any values that satisfy every formula are the ones `scratch` finds, at least on a set of cells
that contains its own inputs. -/
theorem Valid.eq_scratch {s : Sheet} (h : s.Valid) (P : Cell → Prop) (hP : ∀ c, P c → ∀ d ∈ s.inputs c, P d)
    (v : Cell → Option Value) (hv : ∀ c, P c → c < s.size → v c = some (s.compute c fun d => (v d).getD default)) :
    ∀ c, P c → c < s.size → v c = s.scratch[c]? := by
  suffices ∀ n c, s.rank c < n → P c → c < s.size → v c = s.scratch[c]? from
    fun c => this (s.rank c + 1) c (by omega)
  intro n
  induction n with
  | zero => intro c hc; omega
  | succ n ih =>
    intro c hn hp hc
    rw [hv c hp hc, h.scratch_eq hc]
    congr 1
    apply compute_congr
    intro d hd
    rw [ih d (by have := h.rank_lt hd; omega) (hP c hp d hd) (h.exist c d hd)]
    simp [Array.getD_eq_getD_getElem?]

/-! ## Cells are formulas or typed values -/

def formulaAt (s : Sheet) (c : Cell) : Option Formula :=
  match s[c]? with
  | some { content := .formula f, .. } => some f
  | _ => none

/-- The value typed in a cell, if it is not a formula. -/
def typedValue (s : Sheet) (c : Cell) : Option Value :=
  match s[c]? with
  | some { content := .typed v, .. } => some v
  | _ => none

theorem kinds (s : Sheet) {c : Cell} (hc : c < s.size) :
    (∃ v, s.typedValue c = some v ∧ s.formulaAt c = none) ∨ (∃ f, s.formulaAt c = some f ∧ s.typedValue c = none) := by
  obtain ⟨e, he⟩ : ∃ e, s[c]? = some e := ⟨s[c], Array.getElem?_eq_getElem hc⟩
  unfold typedValue formulaAt
  rw [he]
  rcases e with ⟨v | f, _⟩
  · exact .inl ⟨v, rfl, rfl⟩
  · exact .inr ⟨f, rfl, rfl⟩

theorem inputs_eq (s : Sheet) (c : Cell) : s.inputs c = (s.formulaAt c).elim [] Formula.mentions := by
  unfold inputs formulaAt
  rcases s[c]? with _ | ⟨_ | _, _⟩ <;> rfl

theorem formulaAt_lt {s : Sheet} {c : Cell} {f : Formula} (h : s.formulaAt c = some f) : c < s.size := by
  unfold formulaAt at h
  split at h
  · next heq => exact (Array.getElem?_eq_some_iff.1 heq).1
  · simp at h

theorem compute_formula {s : Sheet} {c : Cell} {f : Formula} (h : s.formulaAt c = some f) (r : Cell → Value) :
    s.compute c r = f.eval r := by
  unfold formulaAt at h
  unfold compute
  split at h <;> simp_all

theorem compute_typed {s : Sheet} {c : Cell} {v : Value} (h : s.typedValue c = some v) (r : Cell → Value) :
    s.compute c r = v := by
  unfold typedValue at h
  unfold compute
  split at h <;> simp_all

/-! ## Edits change neither formulas nor the size -/

/-- `s` and `s'` have the same cells and formulas. Typed values and visibility may differ. -/
structure Same (s s' : Sheet) : Prop where
  size : s'.size = s.size
  formula : ∀ c, s'.formulaAt c = s.formulaAt c

theorem Same.refl (s : Sheet) : Same s s := ⟨rfl, fun _ => rfl⟩

theorem Same.trans {s s' s'' : Sheet} (h : Same s s') (h' : Same s' s'') : Same s s'' :=
  ⟨h'.size.trans h.size, fun c => (h'.formula c).trans (h.formula c)⟩

theorem Same.inputs {s s' : Sheet} (h : Same s s') (c : Cell) : s'.inputs c = s.inputs c := by
  rw [inputs_eq, inputs_eq, h.formula]

theorem Same.dependsOn {s s' : Sheet} (h : Same s s') {a b : Cell} (hab : s'.DependsOn a b) :
    s.DependsOn a b := by
  induction hab with
  | direct hd => exact .direct (h.inputs _ ▸ hd)
  | through hd _ ih => exact .through (h.inputs _ ▸ hd) ih

theorem Same.valid {s s' : Sheet} (h : Same s s') (hv : s.Valid) : s'.Valid where
  exist c d hd := h.size ▸ hv.exist c d (h.inputs c ▸ hd)
  acyclic c hc := hv.acyclic c (h.dependsOn hc)

theorem same_edit (s : Sheet) (e : Edit Value) : Same s (s.edit e) where
  size := by cases e <;> simp [edit]
  formula c := by
    cases e with | _ c' =>
      by_cases h : c' = c
      · subst h
        rcases h : s[c']? with _ | ⟨_ | _, _⟩ <;> simp [edit, formulaAt, Array.getElem?_modify, h]
      · simp [edit, formulaAt, Array.getElem?_modify, h]

theorem same_edits (s : Sheet) (es : List (Edit Value)) : Same s (es.foldl edit s) := by
  induction es generalizing s with
  | nil => exact .refl s
  | cons e es ih => exact (same_edit s e).trans (ih _)

theorem same_after (s : Sheet) (updates : Nat → List (Edit Value)) (k : Nat) : Same s (s.after updates k) := by
  induction k with
  | zero => exact .refl s
  | succ k ih => exact ih.trans (same_edits _ _)

theorem typedValue_edit (s : Sheet) (e : Edit Value) (c : Cell) : (s.edit e).typedValue c =
    match e with
    | .set c' v => if c' = c ∧ (s.typedValue c).isSome then some v else s.typedValue c
    | _ => s.typedValue c := by
  cases e with | _ c' =>
    by_cases h : c' = c
    · subst h
      rcases h : s[c']? with _ | ⟨_ | _, _⟩ <;> simp [edit, typedValue, Array.getElem?_modify, h]
    · simp [edit, typedValue, Array.getElem?_modify, h]

theorem visible_edit (s : Sheet) (e : Edit Value) (c : Cell) : (s.edit e).Visible c ↔
    match e with
    | .set _ _ => s.Visible c
    | .show c' => s.Visible c ∨ (c' = c ∧ c < s.size)
    | .hide c' => s.Visible c ∧ c' ≠ c := by
  cases e with | _ c' =>
    by_cases h : c' = c
    · subst h
      rcases h : s[c']? with _ | ⟨_ | _, _⟩ <;>
        simp_all [edit, Visible, Array.getElem?_modify, Array.getElem?_eq_some_iff] <;> grind
    · simp [edit, Visible, Array.getElem?_modify, h]

/-! ## Counting -/

/-- `n` different numbers below `n` are all the numbers below `n`. -/
theorem mem_of_nodup_length {n : Nat} {l : List Nat} (hn : l.Nodup) (hl : ∀ x ∈ l, x < n) (h : l.length = n)
    {x : Nat} (hx : x < n) : x ∈ l := by
  refine Decidable.byContradiction fun hxl => ?_
  have := (List.nodup_cons.2 ⟨hxl, hn⟩).length_le_of_subset (l₂ := List.range n)
    (fun y hy => by rcases List.mem_cons.1 hy with rfl | hy <;> simp_all)
  simp at this; omega

end Sheet
end Sheet
