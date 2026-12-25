import Sheet.Proofs.Edit

/-!
# Loading

`sort` gives every cell a level above its inputs exactly when no cell depends on itself.
-/
namespace Sheet.Impl

/-! ## Who mentions whom -/

theorem count_users_row (c x d : Cell) (ds : List Cell) (users : Array (List Cell)) :
    (ds.foldl (fun users d => users.modify d (c :: ·)) users).size = users.size ∧
    ((ds.foldl (fun users d => users.modify d (c :: ·)) users).getD d []).count x =
      (users.getD d []).count x + if x = c ∧ d < users.size then ds.count d else 0 := by
  induction ds generalizing users with
  | nil => simp
  | cons e ds ih =>
    simp only [List.foldl_cons]
    refine ⟨(ih _).1.trans (by simp), ?_⟩
    rw [(ih _).2, getD_modify]
    simp only [Array.size_modify, List.count_cons, beq_iff_eq]
    grind

theorem count_users_rows (inputs : Array (List Cell)) (x d : Cell) (cs : List Cell) (users : Array (List Cell)) :
    let r := cs.foldl (init := users) fun users c =>
      (inputs.getD c []).foldl (fun users d => users.modify d (c :: ·)) users
    r.size = users.size ∧ (r.getD d []).count x =
      (users.getD d []).count x + if d < users.size then cs.count x * (inputs.getD x []).count d else 0 := by
  induction cs generalizing users with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons]
    have ⟨h1, h2⟩ := count_users_row c x d (inputs.getD c []) users
    have ⟨i1, i2⟩ := ih ((inputs.getD c []).foldl (fun users d => users.modify d (c :: ·)) users)
    refine ⟨i1.trans h1, ?_⟩
    rw [i2, h1, h2]
    simp only [List.count_cons, beq_iff_eq, Nat.add_mul]
    by_cases hx : c = x
    · subst hx; by_cases hd : d < users.size <;> simp [hd]; omega
    · simp [hx, Ne.symm hx]

theorem count_users (inputs : Array (List Cell)) (hin : ∀ c, ∀ d ∈ inputs.getD c [], d < inputs.size) (x d : Cell) :
    ((usersOf inputs).getD d []).count x = (inputs.getD x []).count d := by
  have ⟨_, h⟩ := count_users_rows inputs x d (List.range inputs.size) (.replicate inputs.size [])
  unfold usersOf
  rw [h]
  have e : ((Array.replicate inputs.size ([] : List Cell)).getD d []).count x = 0 := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> simp
  rw [e]
  by_cases hx : x < inputs.size
  · have : (List.range inputs.size).count x = 1 := by
      have h1 := List.nodup_iff_count.1 (List.nodup_range (n := inputs.size)) x
      have h2 := List.count_pos_iff.2 (List.mem_range.2 hx)
      omega
    simp only [Array.size_replicate, this]
    by_cases hd : d < inputs.size
    · simp [hd]
    · rw [List.count_eq_zero_of_not_mem fun h => hd (hin x d h)]; simp [hd]
  · have : (inputs.getD x []) = [] := by simp [Array.getElem?_eq_none (Nat.le_of_not_lt hx)]
    simp [this]

/-! ## Sorting -/

/-- `D` lists the cells that are done. -/
structure SortOk (inputs : Cell → List Cell) (n : Nat) (D : List Cell) (x : Sorting) : Prop where
  missing_size : x.missing.size = n
  level_size : x.level.size = n
  missing : ∀ p < n, x.missing.getD p 0 = (inputs p).countP (· ∉ D)
  ready : ∀ p, (p ∈ x.ready ∨ p ∈ D) ↔ (p < n ∧ x.missing.getD p 0 = 0)
  nodup : (x.ready ++ D).Nodup
  level : ∀ p < n, ∀ d ∈ inputs p, d ∈ D → x.level.getD d 0 < x.level.getD p 0

theorem arrive_all {n l : Nat} {D : List Cell} {want : Cell → Nat} (us : List Cell) (x : Sorting)
    (hms : x.missing.size = n) (hls : x.level.size = n) (hus : ∀ p ∈ us, p < n)
    (missing : ∀ p < n, x.missing.getD p 0 = want p + us.count p)
    (ready : ∀ p, (p ∈ x.ready ∨ p ∈ D) ↔ (p < n ∧ x.missing.getD p 0 = 0)) (nodup : (x.ready ++ D).Nodup) :
    let y := us.foldl (Sorting.arrive l) x
    y.missing.size = n ∧ y.level.size = n ∧ (∀ p < n, y.missing.getD p 0 = want p) ∧
      (∀ p, (p ∈ y.ready ∨ p ∈ D) ↔ (p < n ∧ y.missing.getD p 0 = 0)) ∧ (y.ready ++ D).Nodup ∧
      (∀ p, p ∉ us → y.level.getD p 0 = x.level.getD p 0) ∧
      (∀ p ∈ us, l ≤ y.level.getD p 0) ∧ (∀ p, x.level.getD p 0 ≤ y.level.getD p 0) := by
  induction us generalizing x with
  | nil => simp_all
  | cons u us ih =>
    have hu : u < n := hus u (by simp)
    have hm := missing u hu
    simp only [List.count_cons_self] at hm
    have hnot : u ∉ x.ready ∧ u ∉ D := by
      have := (not_congr (ready u)).2 (by omega)
      simpa using this
    have hmiss : ∀ p, (x.arrive l u).missing.getD p 0 =
        if p = u then x.missing.getD u 0 - 1 else x.missing.getD p 0 := by
      intro p; simp only [Sorting.arrive, getD_setIfInBounds, hms, hu, and_true]
    have hlev : ∀ p, (x.arrive l u).level.getD p 0 =
        if p = u then max l (x.level.getD p 0) else x.level.getD p 0 := by
      intro p; simp only [Sorting.arrive, getD_modify, hls, hu, and_true]
    have hready : ∀ p, p ∈ (x.arrive l u).ready ↔ p ∈ x.ready ∨ (p = u ∧ x.missing.getD u 0 - 1 = 0) := by
      intro p; simp only [Sorting.arrive]; split <;> simp_all <;> grind
    have := ih (x.arrive l u) (by simp [Sorting.arrive, hms]) (by simp [Sorting.arrive, hls])
      (fun p hp => hus p (by simp [hp]))
      (fun p hp => by
        have := missing p hp
        rw [hmiss]; simp only [List.count_cons, beq_iff_eq] at this
        by_cases hpu : p = u
        · subst hpu; simp at this ⊢; omega
        · simp only [Ne.symm hpu, ite_false] at this; simp [hpu, this])
      (fun p => by
        rw [hready, hmiss]
        have := ready p
        by_cases hpu : p = u
        · subst hpu; simp [hnot, hu]
        · simp only [hpu, false_and, or_false, ite_false]; exact this)
      (by
        simp only [Sorting.arrive]
        split
        · rw [List.cons_append]
          exact List.nodup_cons.2 ⟨by simp [hnot], nodup⟩
        · exact nodup)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := this
    refine ⟨a1, a2, a3, a4, a5, fun p hp => ?_, fun p hp => ?_, fun p => ?_⟩
    · simp only [List.mem_cons, not_or] at hp
      rw [List.foldl_cons, a6 p hp.2, hlev]; simp [hp.1]
    · by_cases hpu : p = u
      · subst hpu
        have := a8 p
        rw [hlev] at this; simp only [ite_true] at this
        simp only [List.foldl_cons]; omega
      · exact a7 p (by simpa [hpu] using hp)
    · have := a8 p
      rw [hlev] at this
      simp only [List.foldl_cons]
      split at this <;> omega

theorem sort_ok {inputs : Cell → List Cell} {users : Array (List Cell)} {n : Nat}
    (hin : ∀ c, ∀ d ∈ inputs c, c < n ∧ d < n)
    (hu : ∀ p d, (users.getD d []).count p = (inputs p).count d) (limit : Nat) (x : Sorting) (D : List Cell)
    (h : SortOk inputs n D x) (hl : limit + D.length = n) :
    ∃ D' x', sort users limit x D.length = (x'.level, D'.length) ∧ SortOk inputs n D' x' ∧
      (x'.ready = [] ∨ D'.length = n) := by
  induction limit generalizing x D with
  | zero => exact ⟨D, x, by unfold sort; rfl, h, .inr (by omega)⟩
  | succ limit ih =>
    rcases x with ⟨_ | ⟨c, ready⟩, missing, level⟩
    · exact ⟨D, _, by unfold sort; rfl, h, .inl rfl⟩
    · have hnd := h.nodup
      simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at hnd
      obtain ⟨⟨hc1, hc2⟩, hnd⟩ := hnd
      have hcr := (h.ready c).1 (.inl (by simp))
      have mem_users : ∀ p, p ∈ users.getD c [] ↔ c ∈ inputs p := fun p => by
        rw [← List.count_pos_iff, hu, List.count_pos_iff]
      have key := arrive_all (n := n) (l := level.getD c 0 + 1) (D := c :: D)
        (want := fun p => (inputs p).countP (· ∉ c :: D)) (users.getD c []) { ready, missing, level }
        h.missing_size h.level_size (fun p hp => (hin p c ((mem_users p).1 hp)).1)
        (fun p hp => by
          have := h.missing p hp
          simp only at this ⊢
          rw [this, hu]
          generalize inputs p = l
          induction l with
          | nil => simp
          | cons a l ih =>
            simp only [List.countP_cons, List.count_cons, ih, List.mem_cons, not_or, beq_iff_eq]
            by_cases ha : a = c
            · subst ha; simp [hc2]; omega
            · simp [ha]; omega)
        (fun p => by
          have := h.ready p
          simp only [List.mem_cons] at this ⊢
          rw [← this]; grind)
        (by
          refine List.nodup_append.2 ?_
          have := List.nodup_append.1 hnd
          refine ⟨this.1, List.nodup_cons.2 ⟨hc2, this.2.1⟩, fun a ha b hb => ?_⟩
          rcases List.mem_cons.1 hb with rfl | hb
          · rintro rfl; exact hc1 ha
          · exact this.2.2 a ha b hb)
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := key
      -- finished cells do not use `c`, so their levels stay put
      have hfix : ∀ d ∈ c :: D, d ∉ users.getD c [] := by
        intro d hd hdu
        have hcd := (mem_users d).1 hdu
        have hd0 := (h.ready d).1 (by rcases List.mem_cons.1 hd with rfl | hd <;> simp [*])
        have := h.missing d hd0.1
        rw [hd0.2] at this
        have := List.countP_eq_zero.1 this.symm c hcd
        simp [hc2] at this
      have := ih ((users.getD c []).foldl (Sorting.arrive (level.getD c 0 + 1)) { ready, missing, level }) (c :: D)
        ⟨a1, a2, a3, a4, a5, fun p hp d hdp hd => by
          rw [a6 d (hfix d hd)]
          rcases List.mem_cons.1 hd with rfl | hd
          · exact a7 p ((mem_users p).2 hdp)
          · exact Nat.lt_of_lt_of_le (h.level p hp d hdp hd) (a8 p)⟩
        (by simp only [List.length_cons]; omega)
      obtain ⟨D', x', e, r⟩ := this
      exact ⟨D', x', by unfold sort; exact e, r⟩

/-! ## Putting a loaded sheet together -/

theorem outline_getElem? (s : Sheet) (c : Cell) : s.outline[c]? = (s[c]?).map fun e => match e.content with
    | .typed v => { e with content := .typed v }
    | .formula f => { e with content := .formula f.mentions } := by
  simp only [Sheet.outline, Array.getElem?_map]
  rcases s[c]? with _ | ⟨_ | _, _⟩ <;> rfl

theorem le_foldl_max (l : List Nat) (a : Nat) : a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    have := ih (max a b)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, by omega, this.2⟩

/-- What a freshly loaded state looks like before anything is computed. -/
structure Loaded (st : State Value) (s : Sheet) : Prop where
  inv : Inv st s
  flushed : Flushed st s
  dirty : ∀ c f, s.formulaAt c = some f → st.isDirty c = true

theorem size_outline (s : Sheet) : s.outline.size = s.size := by simp [Sheet.outline]

theorem inputsOf_outline (s : Sheet) (c : Cell) : (inputsOf s.outline).getD c [] = s.inputs c := by
  simp only [inputsOf, Array.getD_eq_getD_getElem?, Array.getElem?_map, outline_getElem?, Sheet.inputs]
  rcases s[c]? with _ | ⟨_ | _, _⟩ <;> rfl

theorem size_inputsOf (s : Sheet) : (inputsOf s.outline).size = s.size := by simp [inputsOf, Sheet.outline]

theorem levelsOf_ok (s : Sheet) (hex : ∀ c, ∀ d ∈ s.inputs c, d < s.size) :
    ∃ level done, levelsOf (inputsOf s.outline) (usersOf (inputsOf s.outline)) = (level, done) ∧
      (s.Valid → done = s.size) ∧
      (done = s.size → s.Valid ∧ level.size = s.size ∧ ∀ c, ∀ d ∈ s.inputs c, level.getD d 0 < level.getD c 0) := by
  have hin : ∀ c, ∀ d ∈ s.inputs c, c < s.size ∧ d < s.size := fun c d hd =>
    ⟨Sheet.lt_size_of_mem_inputs hd, hex c d hd⟩
  have husers : ∀ p d, ((usersOf (inputsOf s.outline)).getD d []).count p = (s.inputs p).count d := by
    intro p d
    rw [count_users _ (fun c d hd => by rw [size_inputsOf]; exact hex c d (inputsOf_outline s c ▸ hd)),
      inputsOf_outline]
  have hmiss : ∀ p < s.size, ((inputsOf s.outline).map List.length).getD p 0 = (s.inputs p).length := by
    intro p hp
    rw [← inputsOf_outline]
    simp [size_inputsOf, hp]
  obtain ⟨D, x, hsort, hok, hend⟩ := sort_ok (n := s.size) hin husers s.size
    { ready := (List.range s.size).filter fun c => ((inputsOf s.outline).map List.length).getD c 1 = 0
      missing := (inputsOf s.outline).map List.length, level := .replicate s.size 0 } []
    ⟨by simp [size_inputsOf], by simp, fun p hp => by simp only [hmiss p hp]; simp,
      fun p => by
        simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact and_congr_right fun hp => by simp [size_inputsOf, hp],
      by simp only [List.append_nil]; exact List.nodup_range.filter _, by simp⟩ (by simp)
  have hDlt : ∀ p ∈ D, p < s.size := fun p hp => ((hok.ready p).1 (.inr hp)).1
  have hDnd : D.Nodup := (List.nodup_append.1 hok.nodup).2.1
  refine ⟨x.level, D.length, by simpa only [levelsOf, size_inputsOf, List.length_nil] using hsort, fun hv => ?_, fun hdone => ?_⟩
  · rcases hend with hnil | h
    · -- if nothing is ready and the sheet is valid, everything is done
      have hmem : ∀ k p, s.rank p < k → p < s.size → p ∈ D := by
        intro k
        induction k with
        | zero => intro p hp; omega
        | succ k ih =>
          intro p hp hps
          have : x.missing.getD p 0 = 0 := by
            rw [hok.missing p hps]
            refine List.countP_eq_zero.2 fun d hd => ?_
            have := ih d (by have := hv.rank_lt hd; omega) (hex p d hd)
            simp [this]
          have := (hok.ready p).2 ⟨hps, this⟩
          simpa [hnil] using this
      have h1 := (List.nodup_range (n := s.size)).length_le_of_subset (l₂ := D)
        (fun p hp => hmem (s.rank p + 1) p (by omega) (by simpa using hp))
      have h2 := hDnd.length_le_of_subset (l₂ := List.range s.size) (fun p hp => by simpa using hDlt p hp)
      simp at h1 h2; omega
    · exact h
  · have hmem : ∀ p < s.size, p ∈ D := fun p hp => Sheet.mem_of_nodup_length hDnd hDlt hdone hp
    have hlevel : ∀ c, ∀ d ∈ s.inputs c, x.level.getD d 0 < x.level.getD c 0 := fun c d hd =>
      hok.level c (hin c d hd).1 d hd (hmem d (hin c d hd).2)
    exact ⟨⟨hex, Sheet.acyclic_of_rank (fun c => x.level.getD c 0) hlevel⟩, hok.level_size, hlevel⟩

theorem begin_ok (s : Sheet) (plan : Plan) (hv : s.Valid) (hsize : plan.level.size = s.size)
    (hi : ∀ c, plan.inputs.getD c [] = s.inputs c) (hu : ∀ c d, c ∈ plan.users.getD d [] ↔ d ∈ s.inputs c)
    (hl : ∀ c, ∀ d ∈ s.inputs c, plan.level.getD d 0 < plan.level.getD c 0) :
    let st := begin s.outline plan
    Loaded (want st ((List.range s.outline.size).filter fun c => st.visible.getD c false)) s := by
  have htyped : ∀ c, (typedOf s.outline).getD c none = s.typedValue c := by
    intro c
    simp only [typedOf, Array.getD_eq_getD_getElem?, Array.getElem?_map, outline_getElem?, Sheet.typedValue]
    rcases s[c]? with _ | ⟨_ | _, _⟩ <;> rfl
  have hvisible : ∀ c, (s.outline.map (·.visible)).getD c false = true ↔ s.Visible c := by
    intro c
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, outline_getElem?, Sheet.Visible]
    rcases s[c]? with _ | ⟨_ | _, _⟩ <;> simp
  have hdirty : ∀ c, ((typedOf s.outline).map (·.isNone)).getD c false = true ↔ ∃ f, s.formulaAt c = some f := by
    intro c
    simp only [typedOf, Array.getD_eq_getD_getElem?, Array.getElem?_map, outline_getElem?, Sheet.formulaAt]
    rcases s[c]? with _ | ⟨_ | _, _⟩ <;> simp
  have hbound : ∀ c < s.size, plan.level.getD c 0 < plan.level.foldl max 0 + 1 := by
    intro c hc
    have := (le_foldl_max plan.level.toList 0).2 plan.level[c] (by simp)
    rw [Array.foldl_toList] at this
    have e : plan.level.getD c 0 = plan.level[c] := by simp [hsize, hc]
    omega
  have hempty : ∀ l, (Array.replicate (plan.level.foldl max 0 + 1) ([] : List Cell)).getD l [] = [] := by
    intro l; simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
  have hzero : ∀ c, (Array.replicate s.outline.size 0).getD c 0 = 0 := by
    intro c; simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
  intro st
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    want_ok (st := st) ((List.range s.outline.size).filter fun c => st.visible.getD c false)
      (fun c => if st.visible.getD c false = true then 1 else 0)
      ⟨fun l c hc => by simp only [State.waitingAt, st, begin, hempty] at hc; simp at hc, fun l _ => hempty l,
        fun c _ hn => absurd (hzero c) hn⟩
      (fun c hc => by
        obtain ⟨f, hf⟩ := (hdirty c).1 hc
        simpa [st, begin] using hbound c (Sheet.formulaAt_lt hf))
      (fun c hc => by
        have hc : c < s.outline.size := by simpa [st, begin] using hc
        have hd : demand st.plan.inputs st.need c = 0 := by
          refine Nat.eq_zero_of_not_pos fun h => ?_
          obtain ⟨p, _, hp⟩ := exists_of_sumTo_pos h
          simp only [st, begin, hzero] at hp; simp at hp
        rw [hd, show st.needOf c = 0 from hzero c]
        generalize hl : (List.range s.outline.size).filter (fun c => st.visible.getD c false) = l
        have hmem : c ∈ l ↔ st.visible.getD c false = true := by
          rw [← hl, List.mem_filter, List.mem_range]; exact and_iff_right hc
        have h1 := List.nodup_iff_count.1 (hl ▸ List.nodup_range.filter _ : l.Nodup) c
        by_cases h : st.visible.getD c false = true
        · have := List.count_pos_iff.2 (hmem.2 h)
          rw [ite_eq_left h]; omega
        · rw [ite_eq_right h, List.count_eq_zero_of_not_mem fun hm => h (hmem.1 hm)])
  generalize want st _ = st' at *
  have hval : ∀ c, st'.valueOf c = s.typedValue c := fun c => by simp only [State.valueOf, a4]; exact htyped c
  have hall : ∀ c, st'.isDirty c = true ↔ ∃ f, s.formulaAt c = some f := fun c => by
    simp only [State.isDirty, a5]; exact hdirty c
  refine ⟨⟨⟨hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c hc => (hall c).1 hc, ?_, a8⟩, fun c f hf hc => ?_⟩,
    fun c v h => (hval c).trans h, fun c f hf => (hall c).2 ⟨f, hf⟩⟩
  · rw [a1, a7]
    exact ⟨hi, hu, hl, fun c hc => by simpa [st, begin] using hbound c hc⟩
  · rw [a4]; simp [st, begin, typedOf, size_outline]
  · rw [a5]; simp [st, begin, typedOf, size_outline]
  · rw [a6]; simp [st, begin, size_outline]
  · rw [a2]; simp [st, begin, typedOf, size_outline]
  · rw [a3]; simp [st, begin, size_outline]
  · intro c; rw [a2]; exact htyped c
  · intro c; rw [a3]; exact hvisible c
  · intro c hc
    rw [a9 c (by simpa [st, begin, size_outline] using hc), a3, a1]
  · rw [(hall c).2 ⟨f, hf⟩] at hc; simp at hc

theorem load_ok (s : Sheet) :
    (∀ st, load s.outline = some st → s.Valid ∧ Loaded st s) ∧ (s.Valid → ∃ st, load s.outline = some st) := by
  have hall : ((inputsOf s.outline).all fun ds => ds.all (· < s.outline.size)) = true ↔
      ∀ c, ∀ d ∈ s.inputs c, d < s.size := by
    simp only [Array.all_eq_true, List.all_eq_true, decide_eq_true_eq, size_outline]
    constructor
    · intro h c d hd
      have hc : c < (inputsOf s.outline).size := size_inputsOf s ▸ Sheet.lt_size_of_mem_inputs hd
      rw [← inputsOf_outline] at hd
      exact h c hc d (by simpa [hc] using hd)
    · intro h c hc d hd
      exact h c d (by rw [← inputsOf_outline]; simpa [hc] using hd)
  simp only [load]
  by_cases hex : ((inputsOf s.outline).all fun ds => ds.all (· < s.outline.size)) = true
  case neg =>
    rw [ite_eq_right hex]
    exact ⟨by simp, fun h => absurd (hall.2 h.exist) hex⟩
  rw [ite_eq_left hex]
  obtain ⟨level, done, h1, h2, h3⟩ := levelsOf_ok s (hall.1 hex)
  simp only [h1]
  by_cases hdone : done = s.outline.size
  case neg =>
    rw [ite_eq_right hdone]
    exact ⟨by simp, fun h => absurd ((h2 h).trans (size_outline s).symm) hdone⟩
  rw [ite_eq_left hdone]
  obtain ⟨hv, hsize, hl⟩ := h3 (hdone.trans (size_outline s))
  refine ⟨fun st hst => ⟨hv, ?_⟩, fun _ => ⟨_, rfl⟩⟩
  simp only [Option.some.injEq] at hst
  rw [← hst]
  refine begin_ok s _ hv hsize (inputsOf_outline s) (fun c d => ?_) hl
  rw [← List.count_pos_iff, count_users _ (fun c d hd => by
    rw [size_inputsOf]; exact hv.exist c d (inputsOf_outline s c ▸ hd)), inputsOf_outline, List.count_pos_iff]

end Sheet.Impl
