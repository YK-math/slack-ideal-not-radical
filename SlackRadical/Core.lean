module

public import Mathlib

@[expose] public section

namespace SlackRadical

/-- The supports of the 22 columns that are used in the algebraic part. -/
def supp : Fin 22 → Finset (Fin 18) :=
  ![{0, 1, 3}, {2, 4}, {3, 4, 5}, {5, 6}, {1, 2, 7}, {7, 8}, {1, 5, 9}, {9, 10}, {3, 7, 11},
    {11, 12}, {0, 2, 13}, {0, 9, 14}, {14, 15}, {8, 10, 16}, {4, 14, 17}, {0, 6, 8}, {0, 11, 17},
    {3, 14, 16}, {1, 12, 14}, {5, 13, 15}, {2, 11, 16}, {10, 13, 17}]

variable {R : Type*} [CommRing R]

theorem elimination {x y z w : R} (uy : IsUnit y) (uy1 : IsUnit (1 - y)) (uxy : IsUnit (x * y))
    (hF : (x * y - 1) * (2 + y - x) = y ^ 2) (hw : (1 + y) * w = x * y ^ 2)
    (hH : y - x * y - (1 - x * y) * z = 0) (hE : w = y + (1 - y) * z) :
    (x ^ 2 - 2) ^ 2 = 0 := by
  subst hE
  have ux : IsUnit x := isUnit_of_mul_isUnit_left uxy
  have hJ : 2 - x + y - 2 * x * y - y ^ 2 + x ^ 2 * y ^ 2 = 0 := by
    refine (uy.mul_right_eq_zero).1 ?_
    linear_combination (1 - x * y) * hw + (1 - y ^ 2) * hH
  have hD : (x + 2) * (x - 1) * y = x ^ 2 := by
    refine sub_eq_zero.1 ((uy.mul_right_eq_zero).1 ?_)
    linear_combination hF + hJ
  have uD : IsUnit ((x + 2) * (x - 1)) := isUnit_of_mul_isUnit_left (hD ▸ ux.pow 2)
  have u1 : IsUnit (x - 1) := isUnit_of_mul_isUnit_right uD
  have u2 : IsUnit (x - 2) := by
    have : x - 2 = (x + 2) * (x - 1) * (1 - y) := by linear_combination hD
    rw [this]; exact uD.mul uy1
  refine ((u2.mul u1).mul_right_eq_zero).1 ?_
  linear_combination -((x + 2) * (x - 1)) ^ 2 * hF +
    ((x - 1) * ((x + 2) * (x - 1) * y + x ^ 2) + (2 * x - x ^ 2 - 1) * ((x + 2) * (x - 1))) * hD

theorem unit_of {a s t : R} (h : a * s + t = 0) (ht : IsUnit t) : IsUnit a := by
  have : a * s = -t := by linear_combination h
  exact isUnit_of_mul_isUnit_left (this ▸ ht.neg)

theorem ex_mul {a : R} (ha : IsUnit a) (b : R) : ∃ x, b = x * a := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨b * ↑u⁻¹, by simp⟩

theorem cancel {s a b : R} (hs : IsUnit s) (h : a * s = b * s) : a = b := hs.mul_right_cancel h

/-- The algebraic core after normalization of the rows. -/
theorem core_normalized (h : Fin 18 → Fin 3 → R) (s : Fin 18 → Fin 22 → R)
    (hs : ∀ k, ∀ i ∈ supp k, IsUnit (s i k))
    (hrel : ∀ k r, ∑ i ∈ supp k, h i r * s i k = 0)
    (u0 : IsUnit (h 0 0)) (h01 : h 0 1 = 0) (h02 : h 0 2 = 0)
    (u1 : IsUnit (h 1 1)) (h10 : h 1 0 = 0) (h12 : h 1 2 = 0)
    (h20 : h 2 0 = 0) (h21 : h 2 1 = 0)
    (h5 : ∀ r, h 5 r = 1) :
    ((s 9 6 * s 14 11 * s 5 19 * s 15 12) ^ 2 -
      2 * (s 5 6 * s 9 11 * s 15 19 * s 14 12) ^ 2) ^ 2 = 0 := by
  have U : ∀ k i, i ∈ supp k → IsUnit (s i k) := fun k i hi => hs k i hi
  have R0 := fun k => hrel k 0
  have R1 := fun k => hrel k 1
  have R2 := fun k => hrel k 2
  -- the relations
  have a0 := R0 0; have b0 := R1 0; have c0 := R2 0
  have a1 := R0 1; have b1 := R1 1; have c1 := R2 1
  have a2 := R0 2; have b2 := R1 2; have c2 := R2 2
  have a3 := R0 3; have b3 := R1 3; have c3 := R2 3
  have a4 := R0 4; have b4 := R1 4; have c4 := R2 4
  have a5 := R0 5; have b5 := R1 5; have c5 := R2 5
  have a6 := R0 6; have b6 := R1 6; have c6 := R2 6
  have a7 := R0 7; have b7 := R1 7; have c7 := R2 7
  have a8 := R0 8; have b8 := R1 8; have c8 := R2 8
  have a9 := R0 9; have b9 := R1 9; have c9 := R2 9
  have a10 := R0 10; have b10 := R1 10; have c10 := R2 10
  have a11 := R0 11; have b11 := R1 11; have c11 := R2 11
  have a12 := R0 12; have b12 := R1 12; have c12 := R2 12
  have a13 := R0 13; have b13 := R1 13; have c13 := R2 13
  have a14 := R0 14; have b14 := R1 14; have c14 := R2 14
  have a15 := R0 15; have b15 := R1 15; have c15 := R2 15
  have a16 := R0 16; have b16 := R1 16; have c16 := R2 16
  have a17 := R0 17; have b17 := R1 17; have c17 := R2 17
  have a18 := R0 18; have b18 := R1 18; have c18 := R2 18
  have a19 := R0 19; have b19 := R1 19; have c19 := R2 19
  have a20 := R0 20; have b20 := R1 20; have c20 := R2 20
  have a21 := R0 21; have b21 := R1 21; have c21 := R2 21
  clear R0 R1 R2 hrel
  simp [supp, h01, h02, h10, h12, h20, h21, h5] at a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 a5 b5 c5 a6 b6 c6 a7 b7 c7 a8 b8 c8 a9 b9 c9 a10 b10 c10 a11 b11 c11 a12 b12 c12 a13 b13 c13 a14 b14 c14 a15 b15 c15 a16 b16 c16 a17 b17 c17 a18 b18 c18 a19 b19 c19 a20 b20 c20 a21 b21 c21
  have z1 : h 4 0 = 0 := ((U 1 4 (by decide)).mul_left_eq_zero).1 a1
  have z2 : h 4 1 = 0 := ((U 1 4 (by decide)).mul_left_eq_zero).1 b1
  have z3 : h 7 0 = 0 := ((U 4 7 (by decide)).mul_left_eq_zero).1 a4
  have z4 : h 13 1 = 0 := ((U 10 13 (by decide)).mul_left_eq_zero).1 b10
  have z5 : h 3 2 = 0 := ((U 0 3 (by decide)).mul_left_eq_zero).1 c0
  simp only [z1, z2, z3, z4, z5, zero_mul, zero_add] at *
  have z6 : h 8 0 = 0 := ((U 5 8 (by decide)).mul_left_eq_zero).1 a5
  simp only [z6, zero_mul, zero_add, add_zero] at *
  -- the second, fourth and fifth points
  have e3 : h 3 1 = h 3 0 := cancel (U 2 3 (by decide)) (by linear_combination b2 - a2)
  have e61 : h 6 1 = h 6 0 := cancel (U 3 6 (by decide)) (by linear_combination b3 - a3)
  have e62 : h 6 2 = h 6 0 := cancel (U 3 6 (by decide)) (by linear_combination c3 - a3)
  have e8 : h 8 2 = h 8 1 := cancel (U 15 8 (by decide)) (by
    rw [e61] at b15; rw [e62] at c15; linear_combination c15 - b15)
  have e7 : h 7 2 = h 7 1 := cancel (U 5 7 (by decide)) (by
    rw [e8] at c5; linear_combination c5 - b5)
  rw [e3] at b8 b17
  rw [e7] at c8
  rw [e8] at c13
  -- the seventh point and `x`
  have v9 : IsUnit (h 9 0) := unit_of (s := s 9 6) (by linear_combination a6) (U 6 5 (by decide))
  have e9 : h 9 2 = h 9 0 := cancel (U 6 9 (by decide)) (by linear_combination c6 - a6)
  obtain ⟨x, hx⟩ := ex_mul v9 (h 9 1)
  have e10 : h 10 2 = h 10 0 := cancel (U 7 10 (by decide)) (by
    rw [e9] at c7; linear_combination c7 - a7)
  have x10 : h 10 1 = x * h 10 0 := cancel (U 7 10 (by decide)) (by
    rw [hx] at b7; linear_combination b7 - x * a7)
  -- the eighth point and `y`
  have v3 : IsUnit (h 3 0) := unit_of (s := s 3 0) (by linear_combination a0) (u0.mul (U 0 0 (by decide)))
  have v11 : IsUnit (h 11 0) := unit_of (s := s 11 8) (by linear_combination a8) (v3.mul (U 8 3 (by decide)))
  obtain ⟨y, hy⟩ := ex_mul v11 (h 11 2)
  have e11 : h 11 1 = (1 + y) * h 11 0 := cancel (U 8 11 (by decide)) (by
    rw [hy] at c8; linear_combination b8 - a8 - c8)
  have v7 : IsUnit (h 7 1) := unit_of (s := s 7 4) (by linear_combination b4) (u1.mul (U 4 1 (by decide)))
  have uy : IsUnit y := by
    have : IsUnit (h 11 2) := unit_of (s := s 11 8) (by linear_combination c8) (v7.mul (U 8 7 (by decide)))
    rw [hy] at this; exact isUnit_of_mul_isUnit_left this
  have y12 : h 12 2 = y * h 12 0 := cancel (U 9 12 (by decide)) (by
    rw [hy] at c9; linear_combination c9 - y * a9)
  -- the ninth point and `z`
  have v13 : IsUnit (h 13 0) := unit_of (s := s 13 10) (by linear_combination a10) (u0.mul (U 10 0 (by decide)))
  obtain ⟨z, hz⟩ := ex_mul v13 (h 13 2)
  -- the tenth point
  have v12 : IsUnit (h 12 0) := unit_of (s := s 12 9) (by linear_combination a9) (v11.mul (U 9 11 (by decide)))
  have v14 : IsUnit (h 14 0) := unit_of (s := s 14 18) (by linear_combination a18) (v12.mul (U 18 12 (by decide)))
  have y14 : h 14 2 = y * h 14 0 := cancel (U 18 14 (by decide)) (by
    rw [y12] at c18; linear_combination c18 - y * a18)
  rw [e9, y14] at c11
  have x14 : h 14 1 = x * y * h 14 0 := cancel (U 11 14 (by decide)) (by
    rw [hx] at b11; linear_combination b11 - x * c11)
  have uy1 : IsUnit (1 - y) := unit_of (s := h 14 0 * s 14 11) (t := h 0 0 * s 0 11)
    (by linear_combination a11 - c11) (u0.mul (U 11 0 (by decide)))
  have v15 : IsUnit (h 15 0) := unit_of (s := s 15 12) (by linear_combination a12) (v14.mul (U 12 14 (by decide)))
  have x15 : h 15 1 = x * y * h 15 0 := cancel (U 12 15 (by decide)) (by
    rw [x14] at b12; linear_combination b12 - x * y * a12)
  have y15 : h 15 2 = y * h 15 0 := cancel (U 12 15 (by decide)) (by
    rw [y14] at c12; linear_combination c12 - y * a12)
  rw [x15] at b19
  rw [y15, hz] at c19
  have uxy : IsUnit (x * y) := unit_of (s := h 15 0 * s 15 19) (t := s 5 19)
    (by linear_combination b19) (U 19 5 (by decide))
  have hH : y - x * y - (1 - x * y) * z = 0 := by
    refine ((v15.mul (U 19 15 (by decide))).mul_right_eq_zero).1 ?_
    linear_combination c19 - b19 - z * (a19 - b19)
  -- the eleventh point
  have v16 : IsUnit (h 16 0) := unit_of (s := s 16 20) (by linear_combination a20) (v11.mul (U 20 11 (by decide)))
  have y16 : h 16 1 = (1 + y) * h 16 0 := cancel (U 20 16 (by decide)) (by
    rw [e11] at b20; linear_combination b20 - (1 + y) * a20)
  have w16 : h 16 2 = (2 + y - x) * h 16 0 := cancel (U 13 16 (by decide)) (by
    rw [y16, x10] at b13; rw [e10] at c13; linear_combination c13 - b13 + (x - 1) * a13)
  -- the twelfth point and `w`
  have v17 : IsUnit (h 17 0) := unit_of (s := s 17 14) (by linear_combination a14) (v14.mul (U 14 14 (by decide)))
  have x17 : h 17 1 = x * y * h 17 0 := cancel (U 14 17 (by decide)) (by
    rw [x14] at b14; linear_combination b14 - x * y * a14)
  obtain ⟨w, hw⟩ := ex_mul v17 (h 17 2)
  -- the remaining four relations
  have hF : (x * y - 1) * (2 + y - x) = y ^ 2 := by
    rw [x14, y16] at b17
    rw [y14, w16] at c17
    refine sub_eq_zero.1 (((v16.mul (U 17 16 (by decide))).mul_right_eq_zero).1 ?_)
    linear_combination (x * y - 1) * c17 - y * (b17 - a17)
  have hW : (1 + y) * w = x * y ^ 2 := by
    rw [e11, x17] at b16
    rw [hy, hw] at c16
    refine sub_eq_zero.1 (((v17.mul (U 16 17 (by decide))).mul_right_eq_zero).1 ?_)
    linear_combination (1 + y) * c16 - y * b16
  have hE : w = y + (1 - y) * z := by
    rw [x10, x17] at b21
    rw [e10, hz, hw] at c21
    have ux : IsUnit x := isUnit_of_mul_isUnit_left uxy
    have k : h 10 0 * s 10 21 + y * (h 17 0 * s 17 21) = 0 :=
      (ux.mul_right_eq_zero).1 (by linear_combination b21)
    refine sub_eq_zero.1 (((v17.mul (U 21 17 (by decide))).mul_right_eq_zero).1 ?_)
    linear_combination c21 - z * a21 - (1 - z) * k
  have fin := elimination uy uy1 uxy hF hW hH hE
  have rat : s 9 6 * s 14 11 * s 5 19 * s 15 12 = x * (s 5 6 * s 9 11 * s 15 19 * s 14 12) := by
    refine sub_eq_zero.1 (((((v9.mul v14).mul v15).mul uy).mul_right_eq_zero).1 ?_)
    linear_combination (h 14 0 * h 15 0 * y * s 14 11 * s 5 19 * s 15 12) * a6
      - (s 5 6 * h 15 0 * s 5 19 * s 15 12) * c11 + (s 5 6 * h 9 0 * s 9 11 * h 15 0 * s 15 12) * b19
      - (s 5 6 * h 9 0 * s 9 11 * x * y * h 15 0 * s 15 19) * a12
  rw [rat]
  linear_combination (s 5 6 * s 9 11 * s 15 19 * s 14 12) ^ 4 * fin

/-- A matrix whose minors of size 16 vanish and which has an invertible minor of size 15 has a left
kernel with the identity matrix in the remaining three rows. -/
theorem exists_leftKernel {κ : Type*} (S : Fin 3 ⊕ Fin 15 → κ → R) (c : Fin 15 → κ)
    (hu : IsUnit (Matrix.of fun i j => S (Sum.inr i) (c j)).det)
    (hm : ∀ (a : Fin 16 → Fin 3 ⊕ Fin 15) (b : Fin 16 → κ),
      (Matrix.of fun i j => S (a i) (b j)).det = 0) :
    ∃ H : Matrix (Fin 3) (Fin 15) R, ∀ r k, S (Sum.inl r) k = ∑ j, H r j * S (Sum.inr j) k := by
  set T : Matrix (Fin 15) (Fin 15) R := Matrix.of fun i j => S (Sum.inr i) (c j) with hT
  let _ : Invertible T := Matrix.invertibleOfIsUnitDet T hu
  refine ⟨(Matrix.of fun i j => S (Sum.inl i) (c j)) * ⅟T, fun r k => ?_⟩
  let a' : Fin 15 ⊕ Unit → Fin 3 ⊕ Fin 15 := Sum.elim Sum.inr fun _ => Sum.inl r
  let b' : Fin 15 ⊕ Unit → κ := Sum.elim c fun _ => k
  let e : Fin 16 ≃ Fin 15 ⊕ Unit := Fintype.equivOfCardEq (by simp)
  have h1 : (Matrix.of fun i j => S (a' i) (b' j)).det = 0 := by
    rw [← Matrix.det_submatrix_equiv_self e]
    exact hm (a' ∘ e) (b' ∘ e)
  have h2 : (Matrix.of fun i j => S (a' i) (b' j)) =
      Matrix.fromBlocks T (Matrix.of fun i _ => S (Sum.inr i) k)
        (Matrix.of fun _ j => S (Sum.inl r) (c j)) (Matrix.of fun _ _ => S (Sum.inl r) k) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  rw [h2, Matrix.det_fromBlocks₁₁, hu.mul_right_eq_zero] at h1
  simp only [Matrix.det_unique, Matrix.sub_apply, Matrix.of_apply] at h1
  rw [sub_eq_zero.1 h1]
  simp [Matrix.mul_apply]

/-- The square of the binomial vanishes in every ring in which the minors of size 16 vanish and the
entries on the supports are invertible. -/
theorem core (S : Fin 18 → Fin 22 → R) (hs : ∀ k, ∀ i ∈ supp k, IsUnit (S i k))
    (h0 : ∀ k, ∀ i ∉ supp k, S i k = 0)
    (hm : ∀ (a : Fin 16 → Fin 18) (b : Fin 16 → Fin 22),
      (Matrix.of fun i j => S (a i) (b j)).det = 0) :
    ((S 9 6 * S 14 11 * S 5 19 * S 15 12) ^ 2 -
      2 * (S 5 6 * S 9 11 * S 15 19 * S 14 12) ^ 2) ^ 2 = 0 := by
  let old : Fin 3 → Fin 18 := ![0, 1, 2]
  let new : Fin 15 → Fin 18 := ![3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
  let c : Fin 15 → Fin 22 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  have hdet : IsUnit (Matrix.of fun i j => S (new i) (c j)).det := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun j _ => ?_
      refine hs _ _ ?_
      revert j; decide
    · intro i j hij
      refine h0 _ _ ?_
      revert i j; decide
  obtain ⟨H, hH⟩ := exists_leftKernel (fun i => S (Sum.elim old new i)) c hdet
    (fun a b => hm (fun i => Sum.elim old new (a i)) b)
  have hH' : ∀ r k, S (old r) k = ∑ j, H r j * S (new j) k := hH
  have U : ∀ k i, i ∈ supp k → IsUnit (S i k) := fun k i hi => hs k i hi
  have Z : ∀ k i, i ∉ supp k → S i k = 0 := fun k i hi => h0 k i hi
  have key : ∀ k r, S (old r) k = ∑ j ∈ Finset.univ.filter (fun j => new j ∈ supp k),
      H r j * S (new j) k := by
    intro k r
    rw [hH', Finset.sum_filter_of_ne]
    intro j _ hj
    by_contra hn
    exact hj (by rw [Z _ _ hn, mul_zero])
  have F0 : (Finset.univ.filter fun j => new j ∈ supp 0) = {0} := by decide
  have F1 : (Finset.univ.filter fun j => new j ∈ supp 1) = {1} := by decide
  have F2 : (Finset.univ.filter fun j => new j ∈ supp 2) = {0, 1, 2} := by decide
  have K0 := key 0
  have K1 := key 1
  have K2 := key 2
  rw [F0] at K0
  rw [F1] at K1
  rw [F2] at K2
  have k00 : S 0 0 = H 0 0 * S 3 0 := by
    have := K0 0
    simp at this
    exact this
  have k10 : S 1 0 = H 1 0 * S 3 0 := by
    have := K0 1
    simp at this
    exact this
  have k20 : S 2 0 = H 2 0 * S 3 0 := by
    have := K0 2
    simp at this
    exact this
  have k01 : S 0 1 = H 0 1 * S 4 1 := by
    have := K1 0
    simp at this
    exact this
  have k11 : S 1 1 = H 1 1 * S 4 1 := by
    have := K1 1
    simp at this
    exact this
  have k21 : S 2 1 = H 2 1 * S 4 1 := by
    have := K1 2
    simp at this
    exact this
  have k02 : S 0 2 = H 0 0 * S 3 2 + (H 0 1 * S 4 2 + H 0 2 * S 5 2) := by
    have := K2 0
    simp at this
    exact this
  have k12 : S 1 2 = H 1 0 * S 3 2 + (H 1 1 * S 4 2 + H 1 2 * S 5 2) := by
    have := K2 1
    simp at this
    exact this
  have k22 : S 2 2 = H 2 0 * S 3 2 + (H 2 1 * S 4 2 + H 2 2 * S 5 2) := by
    have := K2 2
    simp at this
    exact this
  rw [Z 0 2 (by decide)] at k20
  rw [Z 1 0 (by decide)] at k01
  rw [Z 1 1 (by decide)] at k11
  rw [Z 2 0 (by decide)] at k02
  rw [Z 2 1 (by decide)] at k12
  rw [Z 2 2 (by decide)] at k22
  have q20 : H 2 0 = 0 := ((U 0 3 (by decide)).mul_left_eq_zero).1 k20.symm
  have q01 : H 0 1 = 0 := ((U 1 4 (by decide)).mul_left_eq_zero).1 k01.symm
  have q11 : H 1 1 = 0 := ((U 1 4 (by decide)).mul_left_eq_zero).1 k11.symm
  have v0 : IsUnit (H 0 0) := isUnit_of_mul_isUnit_left (k00 ▸ U 0 0 (by decide))
  have v1 : IsUnit (H 1 0) := isUnit_of_mul_isUnit_left (k10 ▸ U 0 1 (by decide))
  have v2 : IsUnit (H 2 1) := isUnit_of_mul_isUnit_left (k21 ▸ U 1 2 (by decide))
  have d0 : IsUnit (H 0 2) := unit_of (s := S 5 2) (t := H 0 0 * S 3 2)
    (by rw [q01] at k02; linear_combination -k02) (v0.mul (U 2 3 (by decide)))
  have d1 : IsUnit (H 1 2) := unit_of (s := S 5 2) (t := H 1 0 * S 3 2)
    (by rw [q11] at k12; linear_combination -k12) (v1.mul (U 2 3 (by decide)))
  have d2 : IsUnit (H 2 2) := unit_of (s := S 5 2) (t := H 2 1 * S 4 2)
    (by rw [q20] at k22; linear_combination -k22) (v2.mul (U 2 4 (by decide)))
  have hd : ∀ r, ∃ e, IsUnit e ∧ e * H r 2 = 1 := by
    intro r
    have : IsUnit (H r 2) := by fin_cases r <;> assumption
    obtain ⟨u, hu⟩ := this
    exact ⟨↑u⁻¹, Units.isUnit _, by rw [← hu]; simp⟩
  choose e ue he using hd
  let h : Fin 18 → Fin 3 → R := fun i r =>
    Fin.append (m := 3) (n := 15) (fun q => if q = r then -e r else 0) (fun j => e r * H r j) i
  have ho : ∀ q r, h (old q) r = if q = r then -e r else 0 := by
    intro q r; fin_cases q <;> rfl
  have hn : ∀ j r, h (new j) r = e r * H r j := by
    intro j r; fin_cases j <;> rfl
  refine core_normalized h S hs (fun k r => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun r => ?_
  · have h1 : ∑ i ∈ supp k, h i r * S i k = ∑ i, h i r * S i k :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by rw [Z k i hi, mul_zero]
    rw [h1]
    have h2 : ∑ i, h i r * S i k = ∑ q, h (old q) r * S (old q) k + ∑ j, h (new j) r * S (new j) k := by
      rw [show (∑ i : Fin 18, h i r * S i k) = ∑ i : Fin (3 + 15), h i r * S i k from rfl,
        Fin.sum_univ_add]
      congr 1
    rw [h2]
    simp only [ho, hn, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hH' r k, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by ring
  · exact (ho 0 0).symm ▸ (by simpa using ue 0)
  · exact ho 0 1
  · exact ho 0 2
  · exact (ho 1 1).symm ▸ (by simpa using ue 1)
  · exact ho 1 0
  · exact ho 1 2
  · exact ho 2 0
  · exact ho 2 1
  · exact (hn 2 r).trans (he r)

end SlackRadical
