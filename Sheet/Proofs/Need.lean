import Sheet.Engine
import Sheet.Proofs.Scratch

/-!
# Counting reasons

`need c` should equal one if `c` is visible, plus the number of times needed cells mention `c`.
`retain` and `release` restore that equation after `todo` cells gained or lost a reason.
-/
namespace Sheet.Impl

def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_congr {n : Nat} {f g : Nat → Nat} (h : ∀ q < n, f q = g q) : sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, h n (by omega), ih fun q hq => h q (by omega)]

theorem sumTo_change {n p : Nat} {f g : Nat → Nat} (hp : p < n) (h : ∀ q < n, q ≠ p → f q = g q) :
    sumTo n f + g p = sumTo n g + f p := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases hpn : p = n
    · subst hpn
      rw [sumTo_congr fun q hq => h q (by omega) (by omega)]; omega
    · have := ih (by omega) fun q hq => h q (by omega)
      have := h n (by omega) (by omega)
      omega

theorem le_sumTo {n p : Nat} (f : Nat → Nat) (hp : p < n) : f p ≤ sumTo n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    by_cases hpn : p = n
    · subst hpn; omega
    · have := ih (by omega); omega

theorem exists_of_sumTo_pos {n : Nat} {f : Nat → Nat} (h : 0 < sumTo n f) : ∃ p < n, 0 < f p := by
  induction n with
  | zero => simp [sumTo] at h
  | succ n ih =>
    simp only [sumTo] at h
    by_cases hn : 0 < f n
    · exact ⟨n, by omega, hn⟩
    · obtain ⟨p, hp, hf⟩ := ih (by omega)
      exact ⟨p, by omega, hf⟩

/-- How many times needed cells mention `c`. -/
def demand (inputs : Array (List Cell)) (need : Array Nat) (c : Cell) : Nat :=
  sumTo need.size fun p => if need.getD p 0 = 0 then 0 else (inputs.getD p []).count c

theorem getD_set {α : Type} (a : Array α) (i j : Nat) (x d : α) (h : i < a.size) :
    (a.set i x).getD j d = if j = i then x else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_set]; grind

theorem demand_set (inputs : Array (List Cell)) (need : Array Nat) (p k : Nat) (hp : p < need.size) (c : Cell) :
    demand inputs (need.set p k) c + (if need[p] = 0 then 0 else (inputs.getD p []).count c)
      = demand inputs need c + (if k = 0 then 0 else (inputs.getD p []).count c) := by
  have := sumTo_change (n := need.size) (p := p)
    (f := fun q => if (need.set p k).getD q 0 = 0 then 0 else (inputs.getD q []).count c)
    (g := fun q => if need.getD q 0 = 0 then 0 else (inputs.getD q []).count c) hp
    (by intro q _ hq; simp only [getD_set, hq, ite_false])
  simp only [getD_set, ite_true] at this
  simp only [demand, Array.size_set, getD_set]
  have e : need.getD p 0 = need[p] := by simp [hp]
  rw [e] at this
  exact this

theorem retain_spec (inputs : Array (List Cell)) (base : Cell → Nat) (todo : List Cell) (need : Array Nat)
    (woken : List Cell)
    (h : ∀ c < need.size, need.getD c 0 + todo.count c = base c + demand inputs need c) :
    let r := retain inputs todo need woken
    r.1.size = need.size ∧ (∀ c < need.size, r.1.getD c 0 = base c + demand inputs r.1 c) ∧
      (∀ c, need.getD c 0 ≠ 0 → r.1.getD c 0 ≠ 0) ∧
      (∀ c, c ∈ r.2 ↔ c ∈ woken ∨ (need.getD c 0 = 0 ∧ r.1.getD c 0 ≠ 0)) := by
  fun_induction retain inputs todo need woken with
  | case1 need woken => simpa using h
  | case2 need woken c todo hc h0 ih =>
    have e : need.getD c 0 = 0 := by simp [hc, h0]
    have := ih (by
      intro d hd
      have h1 := h d (by simpa using hd)
      have h2 := demand_set inputs need c 1 hc d
      simp only [getD_set, List.count_append, List.count_cons, h0, beq_iff_eq] at h1 h2 ⊢
      split at h1 <;> grind)
    simp only [Array.size_set, getD_set] at this ⊢
    obtain ⟨a, b, c', d⟩ := this
    refine ⟨a, b, fun x hx => c' x (by split <;> simp_all), fun x => ?_⟩
    rw [d x]
    have := c' x
    by_cases hx : x = c
    · subst hx; simp_all
    · simp [hx]
  | case3 need woken c todo hc h0 ih =>
    have e : need.getD c 0 = need[c] := by simp [hc]
    have := ih (by
      intro d hd
      have h1 := h d (by simpa using hd)
      have h2 := demand_set inputs need c (need[c] + 1) hc d
      simp only [getD_set, List.count_cons, h0, beq_iff_eq] at h1 h2 ⊢
      split at h1 <;> grind)
    simp only [Array.size_set, getD_set] at this ⊢
    obtain ⟨a, b, c', d⟩ := this
    refine ⟨a, b, fun x hx => c' x (by split <;> simp_all), fun x => ?_⟩
    rw [d x]
    by_cases hx : x = c
    · subst hx; simp_all
    · simp [hx]
  | case4 need woken c todo hc ih =>
    refine ih fun d hd => ?_
    have := h d hd
    rw [List.count_cons_of_ne (by rintro rfl; exact hc hd)] at this
    exact this

theorem release_spec (inputs : Array (List Cell)) (base : Cell → Nat) (todo : List Cell) (need : Array Nat)
    (h : ∀ c < need.size, need.getD c 0 = base c + demand inputs need c + todo.count c) :
    let r := release inputs todo need
    r.size = need.size ∧ (∀ c < need.size, r.getD c 0 = base c + demand inputs r c) ∧
      (∀ c, r.getD c 0 ≠ 0 → need.getD c 0 ≠ 0) := by
  fun_induction release inputs todo need with
  | case1 need => simpa using h
  | case2 need c todo hc h0 ih =>
    have := ih (by
      intro d hd
      have h1 := h d (by simpa using hd)
      have h2 := demand_set inputs need c 0 hc d
      have e : need.getD c 0 = need[c] := by simp [hc]
      simp only [getD_set, List.count_append, List.count_cons, h0, beq_iff_eq] at h1 h2 ⊢
      split at h1 <;> grind)
    simp only [Array.size_set, getD_set] at this ⊢
    obtain ⟨a, b, c'⟩ := this
    refine ⟨a, b, fun x hx => ?_⟩
    have := c' x hx
    split at this <;> simp_all
  | case3 need c todo hc h0 ih =>
    have e : need.getD c 0 = need[c] := by simp [hc]
    have pos := h c hc
    simp only [List.count_cons_self] at pos
    have := ih (by
      intro d hd
      have h1 := h d (by simpa using hd)
      have h2 := demand_set inputs need c (need[c] - 1) hc d
      have : ¬ need[c] = 0 := by omega
      have : ¬ need[c] - 1 = 0 := by omega
      simp only [getD_set, List.count_cons, beq_iff_eq, *, ite_false] at h1 h2 ⊢
      split at h1 <;> grind)
    simp only [Array.size_set, getD_set] at this ⊢
    obtain ⟨a, b, c'⟩ := this
    refine ⟨a, b, fun x hx => ?_⟩
    have := c' x hx
    split at this <;> simp_all <;> omega
  | case4 need c todo hc ih =>
    refine ih fun d hd => ?_
    have := h d hd
    rw [List.count_cons_of_ne (by rintro rfl; exact hc hd)] at this
    exact this

end Sheet.Impl
