module

public import Mathlib
public import SlackRadical.Classify

@[expose] public section

open TrivSqZeroExt

namespace SlackRadical

/-- The embedding of `ℤ[√2]` in the complex numbers. -/
noncomputable def rhoC : ℤ√2 →+* ℂ := Complex.ofRealHom.comp rho

theorem rhoC_ne {u : ℤ√2} (h : u ≠ 0) : rhoC u ≠ 0 := fun h0 =>
  h (rho_eq_zero.1 (Complex.ofReal_eq_zero.1 h0))

/-- The 18 vectors over the dual numbers. -/
noncomputable def gt (i : Fin 18) (r : Fin 3) : DualNumber ℂ :=
  inl (rhoC (g0 i r)) + inr (rhoC (g1 i r))

theorem fst_gt (i r) : (gt i r).fst = rhoC (g0 i r) := by simp [gt]

theorem snd_gt (i r) : (gt i r).snd = rhoC (g1 i r) := by simp [gt]

theorem fst_det3 (i j k : Fin 18) :
    (det3 (gt i) (gt j) (gt k)).fst = rhoC (det3 (g0 i) (g0 j) (g0 k)) := by
  simp [det3, fst_gt]

theorem snd_det3 (i j k : Fin 18) :
    (det3 (gt i) (gt j) (gt k)).snd = rhoC (ddet (g0 i) (g1 i) (g0 j) (g1 j) (g0 k) (g1 k)) := by
  simp [det3, ddet, fst_gt, snd_gt]
  ring

theorem fst_cr (e : Fin 3) (i j : Fin 18) :
    (cr e (gt i) (gt j)).fst = rhoC (cr e (g0 i) (g0 j)) := by
  fin_cases e <;> simp [cr, fst_gt]

theorem isUnit_of_fst {x : DualNumber ℂ} {u : ℤ√2} (h : x.fst = rhoC u) (hu : u ≠ 0) : IsUnit x := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, h]
  exact (rhoC_ne hu).isUnit

theorem same3_ne {p q r : ℤ√2} (h : same3 p q r = true) : p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 := by
  obtain ⟨s, -, h1, h2, h3⟩ := same3_iff.1 h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp at h1 h2 h3

/-- Every column of the slack matrix lifts to the dual numbers. -/
theorem exists_lift {T : Finset (Fin 18)} (h : Circ T) : ∃ c : Fin 18 → DualNumber ℂ,
    (∀ r, ∑ i, c i * gt i r = 0) ∧ (∀ i ∉ T, c i = 0) ∧ ∀ i ∈ T, IsUnit (c i) := by
  rcases (circ_iff T).1 h with ⟨i, j, hij, rfl, ht⟩ | ⟨i, j, k, ⟨hij, hjk⟩, rfl, ht⟩ |
    ⟨i, j, k, l, ⟨hij, hjk, hkl⟩, rfl, ht⟩
  · have hij := hij.ne
    let c : Fin 18 → DualNumber ℂ := fun m => if m = i then 1 else if m = j then 1 else 0
    have ci : c i = 1 := by simp [c]
    have cj : c j = 1 := by simp [c]
    have c0 : ∀ m ∉ ({i, j} : Finset (Fin 18)), c m = 0 := fun m hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [c, hm]
    have hg : g0 i = -g0 j := by simpa [test2] using ht
    refine ⟨c, fun r => ?_, c0, fun m hm => ?_⟩
    · rw [sum_supp (T := {i, j}) fun m hm => by rw [c0 m hm, zero_mul], Finset.sum_pair hij, ci, cj]
      simp only [gt, hg, g1_neg i j hg, Pi.neg_apply, map_neg]
      ext <;> simp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp [ci, cj]
  · have hik := (hij.trans hjk).ne
    have hij := hij.ne
    have hjk := hjk.ne
    simp only [test3, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨hd, e, he⟩ := ht
    obtain ⟨n1, n2, n3⟩ := same3_ne he
    let c : Fin 18 → DualNumber ℂ := fun m => if m = i then cr e (gt j) (gt k) else
      if m = j then cr e (gt k) (gt i) else if m = k then cr e (gt i) (gt j) else 0
    have ci : c i = cr e (gt j) (gt k) := by simp [c]
    have cj : c j = cr e (gt k) (gt i) := by simp [c, hij.symm]
    have ck : c k = cr e (gt i) (gt j) := by simp [c, hik.symm, hjk.symm]
    have c0 : ∀ m ∉ ({i, j, k} : Finset (Fin 18)), c m = 0 := fun m hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [c, hm]
    have hd' : det3 (gt i) (gt j) (gt k) = 0 := by
      ext
      · rw [fst_det3, hd, map_zero]; rfl
      · rw [snd_det3, ddet_zero i j k hd, map_zero]; rfl
    refine ⟨c, fun r => ?_, c0, fun m hm => ?_⟩
    · rw [sum_supp (T := {i, j, k}) fun m hm => by rw [c0 m hm, zero_mul],
        Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, ci, cj, ck]
      have : cr e (gt j) (gt k) * gt i r + (cr e (gt k) (gt i) * gt j r + cr e (gt i) (gt j) * gt k r)
          = if r = e then det3 (gt i) (gt j) (gt k) else 0 := by
        fin_cases e <;> fin_cases r <;> simp [cr, det3] <;> ring
      rw [this, hd', ite_self]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · rw [ci]; exact isUnit_of_fst (fst_cr _ _ _) n1
      · rw [cj]; exact isUnit_of_fst (fst_cr _ _ _) n2
      · rw [ck]; exact isUnit_of_fst (fst_cr _ _ _) n3
  · have hil := (hij.trans (hjk.trans hkl)).ne
    have hik := (hij.trans hjk).ne
    have hjl := (hjk.trans hkl).ne
    have hij := hij.ne
    have hjk := hjk.ne
    have hkl := hkl.ne
    simp only [test4, Bool.and_eq_true] at ht
    obtain ⟨n1, n2, n3⟩ := same3_ne ht.1
    obtain ⟨-, -, n4⟩ := same3_ne ht.2
    let c : Fin 18 → DualNumber ℂ := fun m => if m = i then det3 (gt j) (gt k) (gt l) else
      if m = j then -det3 (gt i) (gt k) (gt l) else if m = k then det3 (gt i) (gt j) (gt l) else
      if m = l then -det3 (gt i) (gt j) (gt k) else 0
    have ci : c i = det3 (gt j) (gt k) (gt l) := by simp [c]
    have cj : c j = -det3 (gt i) (gt k) (gt l) := by simp [c, hij.symm]
    have ck : c k = det3 (gt i) (gt j) (gt l) := by simp [c, hik.symm, hjk.symm]
    have cl : c l = -det3 (gt i) (gt j) (gt k) := by simp [c, hil.symm, hjl.symm, hkl.symm]
    have c0 : ∀ m ∉ ({i, j, k, l} : Finset (Fin 18)), c m = 0 := fun m hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [c, hm]
    refine ⟨c, fun r => ?_, c0, fun m hm => ?_⟩
    · rw [sum_supp (T := {i, j, k, l}) fun m hm => by rw [c0 m hm, zero_mul],
        Finset.sum_insert (by simp [hij, hik, hil]), Finset.sum_insert (by simp [hjk, hjl]),
        Finset.sum_pair hkl, ci, cj, ck, cl]
      fin_cases r <;> simp [det3] <;> ring
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · rw [ci]; exact isUnit_of_fst (fst_det3 _ _ _) n1
      · rw [cj]; exact isUnit_of_fst (by rw [fst_neg, fst_det3, map_neg]) n2
      · rw [ck]; exact isUnit_of_fst (fst_det3 _ _ _) n3
      · rw [cl]; exact isUnit_of_fst (by rw [fst_neg, fst_det3, map_neg]) n4

/-- A product of matrices through dimension 15 has vanishing determinant in size 16. -/
theorem det_mul_eq_zero {R : Type*} [CommRing R] (A : Matrix (Fin 16) (Fin 15) R)
    (B : Matrix (Fin 15) (Fin 16) R) : (A * B).det = 0 := by
  let A' : Matrix (Fin 16) (Fin 16) R := fun i j => Fin.snoc (α := fun _ => R) (A i) 0 j
  let B' : Matrix (Fin 16) (Fin 16) R := fun i j => Fin.snoc (α := fun _ => R) (fun i => B i j) 0 i
  have : A * B = A' * B' := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc (n := 15)]
    simp only [A', B', Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
  rw [this, Matrix.det_mul, Matrix.det_eq_zero_of_column_eq_zero (Fin.last 15), zero_mul]
  intro i; exact Fin.snoc_last (α := fun _ => R) 0 (A i)

theorem gt_old (q r : Fin 3) : gt (Fin.castAdd 15 q) r = if q = r then 1 else 0 := by
  have h0 : g0 (Fin.castAdd 15 q) r = if q = r then 1 else 0 := by revert q r; decide
  have h1 : g1 (Fin.castAdd 15 q) r = 0 := by revert q r; decide
  rw [gt, h0, h1]; split_ifs <;> simp

/-- The minors of size 16 vanish for a matrix whose columns are relations between the vectors. -/
theorem minors_zero {κ : Type*} (S : Fin 18 → κ → DualNumber ℂ)
    (h : ∀ k r, ∑ i, S i k * gt i r = 0) (a : Fin 16 → Fin 18) (b : Fin 16 → κ) :
    (Matrix.of fun i j => S (a i) (b j)).det = 0 := by
  have key : ∀ i : Fin 18, ∃ N : Fin 15 → DualNumber ℂ, ∀ k,
      S i k = ∑ j, N j * S (Fin.natAdd 3 j) k := by
    intro i
    refine Fin.addCases (m := 3) (n := 15) (motive := fun i : Fin (3 + 15) =>
      ∃ N : Fin 15 → DualNumber ℂ, ∀ k, S i k = ∑ j, N j * S (Fin.natAdd 3 j) k)
      (fun q => ?_) (fun q => ?_) i
    · refine ⟨fun j => -gt (Fin.natAdd 3 j) q, fun k => ?_⟩
      have h1 : ∑ i : Fin (3 + 15), S i k * gt i q = 0 := h k q
      rw [Fin.sum_univ_add] at h1
      simp only [gt_old, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] at h1
      rw [eq_neg_of_add_eq_zero_left h1, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · exact ⟨fun j => if j = q then 1 else 0, fun k => by simp⟩
  choose N hN using key
  let A : Matrix (Fin 16) (Fin 15) (DualNumber ℂ) := fun i j => N (a i) j
  let B : Matrix (Fin 15) (Fin 16) (DualNumber ℂ) := fun j k => S (Fin.natAdd 3 j) (b k)
  have : (Matrix.of fun i j => S (a i) (b j)) = A * B := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply]
    exact hN _ _
  rw [this, det_mul_eq_zero]

/-- The value of the binomial at the lifted slack matrix is not zero. -/
theorem value_ne {A B C D : Fin 18 → DualNumber ℂ}
    (hA : ∀ r, ∑ i, A i * gt i r = 0) (hA0 : ∀ i ∉ supp 6, A i = 0) (hAu : ∀ i ∈ supp 6, IsUnit (A i))
    (hB : ∀ r, ∑ i, B i * gt i r = 0) (hB0 : ∀ i ∉ supp 11, B i = 0) (hBu : ∀ i ∈ supp 11, IsUnit (B i))
    (hC : ∀ r, ∑ i, C i * gt i r = 0) (hC0 : ∀ i ∉ supp 19, C i = 0) (hCu : ∀ i ∈ supp 19, IsUnit (C i))
    (hD : ∀ r, ∑ i, D i * gt i r = 0) (hD0 : ∀ i ∉ supp 12, D i = 0)
    (hDu : ∀ i ∈ supp 12, IsUnit (D i)) :
    (A 9 * B 14 * C 5 * D 15) ^ 2 - 2 * (A 5 * B 9 * C 15 * D 14) ^ 2 ≠ 0 := by
  have a := hA 0
  have b := hB 2
  have c := hC 1
  have d := hD 0
  rw [sum_supp fun i hi => by rw [hA0 i hi, zero_mul]] at a
  rw [sum_supp fun i hi => by rw [hB0 i hi, zero_mul]] at b
  rw [sum_supp fun i hi => by rw [hC0 i hi, zero_mul]] at c
  rw [sum_supp fun i hi => by rw [hD0 i hi, zero_mul]] at d
  have r2 : rhoC ⟨0, 1⟩ = (√2 : ℝ) := by simp [rhoC, rho_apply]
  have s2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have v1 : gt 1 0 = 0 := by simp [gt, g0, g1]
  have v5 : gt 5 0 = 1 := by simp [gt, g0, g1]
  have v9 : gt 9 0 = -1 := by simp [gt, g0, g1]
  have w0 : gt 0 2 = 0 := by simp [gt, g0, g1]
  have w9 : gt 9 2 = -1 := by simp [gt, g0, g1]
  have x5 : gt 5 1 = 1 := by simp [gt, g0, g1]
  have x13 : gt 13 1 = 0 := by simp [gt, g0, g1]
  have y14 : gt 14 0 = 1 := by simp [gt, g0, g1]
  have y15 : gt 15 0 = -1 := by simp [gt, g0, g1]
  let x : DualNumber ℂ := inl (rhoC ⟨0, 1⟩) + inr 1
  have xy : gt 15 1 = -(x * gt 14 2) := by
    have e1 : g0 15 1 = -(⟨0, 1⟩ * g0 14 2) := by decide
    have e2 : g1 15 1 = -(⟨0, 1⟩ * g1 14 2 + g0 14 2) := by decide
    ext
    · simp only [fst_gt, e1, fst_neg, fst_mul, map_neg, map_mul, x]; simp
    · simp only [snd_gt, e2, snd_neg, DualNumber.snd_mul, map_neg, map_mul, map_add, x, fst_gt]; simp
  simp [supp, v1, v5, v9, w0, w9, x5, x13, y14, y15, xy] at a b c d
  set y := gt 14 2
  have e : A 9 * B 14 * C 5 * D 15 = x * (A 5 * B 9 * C 15 * D 14) := by
    linear_combination (-B 14 * C 5 * D 15) * a + A 5 * B 14 * D 15 * c
      - A 5 * x * C 15 * B 9 * d + A 5 * x * C 15 * D 15 * b
  have hW : IsUnit (A 5 * B 9 * C 15 * D 14) :=
    (((hAu 5 (by decide)).mul (hBu 9 (by decide))).mul (hCu 15 (by decide))).mul (hDu 14 (by decide))
  rw [e, mul_pow, ← sub_mul]
  intro h0
  have := (hW.pow 2).mul_left_eq_zero.1 h0
  have h1 := congrArg TrivSqZeroExt.snd this
  have s0 : ((√2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at s2; norm_num at s2
  have t2 : (2 : DualNumber ℂ).snd = 0 := TrivSqZeroExt.snd_natCast 2
  simp [x, pow_two, r2, t2] at h1

end SlackRadical
