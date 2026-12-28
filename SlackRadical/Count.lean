module

public import Mathlib
public import SlackRadical.Classify

@[expose] public section

namespace SlackRadical

theorem inj_two {i j i' j' : Fin 18} (h : i < j) (h' : i' < j')
    (e : ({i, j} : Finset (Fin 18)) = {i', j'}) : i = i' ∧ j = j' := by
  have m : StrictMono ![i, j] := by
    rw [Fin.strictMono_iff_lt_succ]; intro a; fin_cases a; simpa
  have m' : StrictMono ![i', j'] := by
    rw [Fin.strictMono_iff_lt_succ]; intro a; fin_cases a; simpa
  have : Set.range ![i, j] = Set.range ![i', j'] := by
    have := congrArg (fun s : Finset (Fin 18) => (s : Set (Fin 18))) e
    simpa only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union,
      Finset.coe_insert, Finset.coe_singleton] using this
  have := (m.range_inj_of_wellFoundedLT m').1 this
  exact ⟨congrFun this 0, congrFun this 1⟩

theorem inj_three {i j k i' j' k' : Fin 18} (h : i < j ∧ j < k) (h' : i' < j' ∧ j' < k')
    (e : ({i, j, k} : Finset (Fin 18)) = {i', j', k'}) : i = i' ∧ j = j' ∧ k = k' := by
  have m : StrictMono ![i, j, k] := by
    rw [Fin.strictMono_iff_lt_succ]; intro a; fin_cases a <;> simp [h]
  have m' : StrictMono ![i', j', k'] := by
    rw [Fin.strictMono_iff_lt_succ]; intro a; fin_cases a <;> simp [h']
  have : Set.range ![i, j, k] = Set.range ![i', j', k'] := by
    have := congrArg (fun s : Finset (Fin 18) => (s : Set (Fin 18))) e
    simpa only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union,
      Finset.coe_insert, Finset.coe_singleton] using this
  have := (m.range_inj_of_wellFoundedLT m').1 this
  exact ⟨congrFun this 0, congrFun this 1, congrFun this 2⟩

theorem inj_four {i j k l i' j' k' l' : Fin 18} (h : i < j ∧ j < k ∧ k < l)
    (h' : i' < j' ∧ j' < k' ∧ k' < l')
    (e : ({i, j, k, l} : Finset (Fin 18)) = {i', j', k', l'}) :
    i = i' ∧ j = j' ∧ k = k' ∧ l = l' := by
  have m : StrictMono ![i, j, k, l] := by
    rw [Fin.strictMono_iff_lt_succ]; intro a; fin_cases a <;> simp [h]
  have m' : StrictMono ![i', j', k', l'] := by
    rw [Fin.strictMono_iff_lt_succ]; intro a; fin_cases a <;> simp [h']
  have : Set.range ![i, j, k, l] = Set.range ![i', j', k', l'] := by
    have := congrArg (fun s : Finset (Fin 18) => (s : Set (Fin 18))) e
    simpa only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union,
      Finset.coe_insert, Finset.coe_singleton] using this
  have := (m.range_inj_of_wellFoundedLT m').1 this
  exact ⟨congrFun this 0, congrFun this 1, congrFun this 2, congrFun this 3⟩

/-- The circuits with two, three and four elements. -/
def C2 : Finset (Finset (Fin 18)) :=
  (Finset.univ.filter fun p : Fin 18 × Fin 18 => p.1 < p.2 ∧ test2 p.1 p.2 = true).image
    fun p => {p.1, p.2}

@[inherit_doc C2]
def C3 : Finset (Finset (Fin 18)) :=
  (Finset.univ.filter fun p : Fin 18 × Fin 18 × Fin 18 =>
    (p.1 < p.2.1 ∧ p.2.1 < p.2.2) ∧ test3 p.1 p.2.1 p.2.2 = true).image
    fun p => {p.1, p.2.1, p.2.2}

@[inherit_doc C2]
def C4 : Finset (Finset (Fin 18)) :=
  (Finset.univ.filter fun p : Fin 18 × Fin 18 × Fin 18 × Fin 18 =>
    (p.1 < p.2.1 ∧ p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2) ∧
      test4 p.1 p.2.1 p.2.2.1 p.2.2.2 = true).image
    fun p => {p.1, p.2.1, p.2.2.1, p.2.2.2}

theorem card_C2 : C2.card = 6 := by
  rw [C2, Finset.card_image_of_injOn, Finset.card_filter, Fintype.sum_prod_type]
  · exact count2
  · rintro ⟨i, j⟩ h ⟨i', j'⟩ h' e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h h'
    obtain ⟨rfl, rfl⟩ := inj_two h.1 h'.1 e
    rfl

theorem card_C3 : C3.card = 16 := by
  rw [C3, Finset.card_image_of_injOn, Finset.card_filter, Fintype.sum_prod_type]
  · simp only [Fintype.sum_prod_type]
    exact count3
  · rintro ⟨i, j, k⟩ h ⟨i', j', k'⟩ h' e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h h'
    obtain ⟨rfl, rfl, rfl⟩ := inj_three h.1 h'.1 e
    rfl

theorem card_C4 : C4.card = 206 := by
  rw [C4, Finset.card_image_of_injOn, Finset.card_filter, Fintype.sum_prod_type]
  · simp only [Fintype.sum_prod_type]
    exact count4
  · rintro ⟨i, j, k, l⟩ h ⟨i', j', k', l'⟩ h' e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h h'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := inj_four h.1 h'.1 e
    rfl

theorem card_of_C2 {T : Finset (Fin 18)} (h : T ∈ C2) : T.card = 2 := by
  simp only [C2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨p, ⟨h, -⟩, rfl⟩ := h
  exact Finset.card_pair h.ne

theorem card_of_C3 {T : Finset (Fin 18)} (h : T ∈ C3) : T.card = 3 := by
  simp only [C3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨p, ⟨⟨h1, h2⟩, -⟩, rfl⟩ := h
  exact Finset.card_eq_three.2 ⟨_, _, _, h1.ne, (h1.trans h2).ne, h2.ne, rfl⟩

theorem card_of_C4 {T : Finset (Fin 18)} (h : T ∈ C4) : T.card = 4 := by
  simp only [C4, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨p, ⟨⟨h1, h2, h3⟩, -⟩, rfl⟩ := h
  rw [Finset.card_insert_of_notMem, Finset.card_eq_three.2 ⟨_, _, _, h2.ne, (h2.trans h3).ne, h3.ne, rfl⟩]
  simp [h1.ne, (h1.trans h2).ne, (h1.trans (h2.trans h3)).ne]

theorem circ_iff_mem (T : Finset (Fin 18)) : Circ T ↔ T ∈ C2 ∪ (C3 ∪ C4) := by
  rw [circ_iff]
  simp only [C2, C3, C4, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.exists]
  refine or_congr ?_ (or_congr ?_ ?_)
  · exact ⟨fun ⟨i, j, h, e, t⟩ => ⟨i, j, ⟨h, t⟩, e.symm⟩, fun ⟨i, j, ⟨h, t⟩, e⟩ => ⟨i, j, h, e.symm, t⟩⟩
  · exact ⟨fun ⟨i, j, k, h, e, t⟩ => ⟨i, j, k, ⟨h, t⟩, e.symm⟩,
      fun ⟨i, j, k, ⟨h, t⟩, e⟩ => ⟨i, j, k, h, e.symm, t⟩⟩
  · exact ⟨fun ⟨i, j, k, l, h, e, t⟩ => ⟨i, j, k, l, ⟨h, t⟩, e.symm⟩,
      fun ⟨i, j, k, l, ⟨h, t⟩, e⟩ => ⟨i, j, k, l, h, e.symm, t⟩⟩

/-- There are 228 positive circuits. -/
theorem ncard_circ : {T | Circ T}.ncard = 228 := by
  have : {T | Circ T} = ((C2 ∪ (C3 ∪ C4) : Finset (Finset (Fin 18))) : Set (Finset (Fin 18))) := by
    ext T; exact circ_iff_mem T
  rw [this, Set.ncard_coe_finset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    card_C2, card_C3, card_C4]
  · refine Finset.disjoint_left.2 fun T h h' => ?_
    have := card_of_C3 h; have := card_of_C4 h'; omega
  · refine Finset.disjoint_left.2 fun T h h' => ?_
    have := card_of_C2 h
    rcases Finset.mem_union.1 h' with h' | h'
    · have := card_of_C3 h'; omega
    · have := card_of_C4 h'; omega

end SlackRadical
