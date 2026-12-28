module

public import Mathlib
public import SlackRadical.Core
public import SlackRadical.Lift
public import SlackRadical.Count
public import SlackRadical.Geometry

@[expose] public section

open Module MvPolynomial

namespace SlackRadical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace Conf

variable (C : Conf E)

/-- The vertex with number `i`. -/
def vert (i : Fin 18) : Vertex C.P := ⟨C.q i, C.q_extreme i⟩

theorem exists_vert (p : Vertex C.P) : ∃ i, C.vert i = p := by
  obtain ⟨i, hi⟩ : (p : E) ∈ Set.range C.q := C.extremePoints_eq ▸ p.2
  exact ⟨i, Subtype.ext hi⟩

instance : Finite (Vertex C.P) := Finite.of_surjective C.vert C.exists_vert

theorem ncard_vertices : (C.P.extremePoints ℝ).ncard = 18 := by
  rw [C.extremePoints_eq, ← Set.image_univ, Set.ncard_image_of_injective _ C.q_injective,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem face_injOn (hE : finrank ℝ E = 14) : Set.InjOn C.face {T | Circ T} := by
  intro S hS T hT h
  ext i
  have h1 := (C.isFacet_face hE hS).2 i
  have h2 := (C.isFacet_face hE hT).2 i
  rw [h] at h1
  exact not_iff_not.1 (h1.symm.trans h2)

theorem facets_eq (hE : finrank ℝ E = 14) : {F | IsFacet C.P F} = C.face '' {T | Circ T} := by
  ext F
  constructor
  · intro hF
    obtain ⟨T, hT, h⟩ := C.exists_circ hE hF
    exact ⟨T, hT, h.symm⟩
  · rintro ⟨T, hT, rfl⟩
    exact (C.isFacet_face hE hT).1

theorem ncard_facets (hE : finrank ℝ E = 14) : {F | IsFacet C.P F}.ncard = 228 := by
  rw [C.facets_eq hE, (C.face_injOn hE).ncard_image, ncard_circ]

theorem finite_facet (hE : finrank ℝ E = 14) : Finite (Facet C.P) := by
  have : {F | IsFacet C.P F}.Finite := by
    rw [C.facets_eq hE]; exact (Set.toFinite _).image _
  exact this.to_subtype

/-- The facet with number `k`. -/
def fac (hE : finrank ℝ E = 14) (k : Fin 22) : Facet C.P :=
  ⟨C.face (supp k), (C.isFacet_face hE (circ_supp k)).1⟩

/-- The entry of the symbolic slack matrix with numbers `i` and `k`. -/
noncomputable def entry (hE : finrank ℝ E = 14) (i : Fin 18) (k : Fin 22) :
    MvPolynomial (SlackVar C.P) ℂ :=
  symbolicSlackMatrix C.P (C.vert i) (C.fac hE k)

theorem entry_zero (hE : finrank ℝ E = 14) {i : Fin 18} {k : Fin 22} (h : i ∉ supp k) :
    C.entry hE i k = 0 :=
  dite_eq_right fun hn => hn (((C.isFacet_face hE (circ_supp k)).2 i).2 h)

theorem entry_X (hE : finrank ℝ E = 14) {i : Fin 18} {k : Fin 22} (h : i ∈ supp k) :
    ∃ s, C.entry hE i k = X s := by
  have hn : C.q i ∉ C.face (supp k) := fun hm => ((C.isFacet_face hE (circ_supp k)).2 i).1 hm h
  exact ⟨⟨(C.vert i, C.fac hE k), hn⟩, dite_eq_left hn⟩

/-- The polynomial whose square lies in the slack ideal. -/
noncomputable def f (hE : finrank ℝ E = 14) : MvPolynomial (SlackVar C.P) ℂ :=
  (C.entry hE 9 6 * C.entry hE 14 11 * C.entry hE 5 19 * C.entry hE 15 12) ^ 2 -
    2 * (C.entry hE 5 6 * C.entry hE 9 11 * C.entry hE 15 19 * C.entry hE 14 12) ^ 2

theorem sq_mem (hE : finrank ℝ E = 14) : C.f hE ^ 2 ∈ slackIdeal C.P := by
  classical
  have := C.finite_facet hE
  have := Fintype.ofFinite (SlackVar C.P)
  rw [slackIdeal, C.finrank_P hE]
  set I := minorIdeal (14 + 2) (symbolicSlackMatrix C.P) with hI
  set m : MvPolynomial (SlackVar C.P) ℂ := ∏ᶠ s, X s with hm
  let m' := Ideal.Quotient.mk I m
  let φ : MvPolynomial (SlackVar C.P) ℂ →+* Localization.Away m' :=
    (algebraMap _ (Localization.Away m')).comp (Ideal.Quotient.mk I)
  have hu : IsUnit (φ m) := IsLocalization.Away.algebraMap_isUnit m'
  have hX : ∀ s, IsUnit (φ (X s)) := fun s => by
    refine isUnit_of_dvd_unit (map_dvd φ ?_) hu
    rw [hm, finprod_eq_prod_of_fintype]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ s)
  have hc := core (fun i k => φ (C.entry hE i k))
    (fun k i hi => by obtain ⟨s, hs⟩ := C.entry_X hE hi; simp only [hs]; exact hX s)
    (fun k i hi => by simp only [C.entry_zero hE hi, map_zero])
    (fun a b => by
      have h1 : ((symbolicSlackMatrix C.P).submatrix (C.vert ∘ a) (C.fac hE ∘ b)).det ∈ I :=
        Ideal.subset_span ⟨_, _, rfl⟩
      have h2 : φ ((symbolicSlackMatrix C.P).submatrix (C.vert ∘ a) (C.fac hE ∘ b)).det = 0 := by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 h1, map_zero]
      rw [RingHom.map_det] at h2
      exact h2)
  have h3 : φ (C.f hE ^ 2) = 0 := by
    rw [← hc, f]
    simp only [map_pow, map_sub, map_mul, map_ofNat]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers m')
    (Localization.Away m') _).1 h3
  refine ⟨N, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  rw [map_mul, map_pow]
  exact hN

theorem notMem (hE : finrank ℝ E = 14) : C.f hE ∉ slackIdeal C.P := by
  classical
  have := C.finite_facet hE
  have := Fintype.ofFinite (SlackVar C.P)
  rw [slackIdeal, C.finrank_P hE]
  rintro ⟨N, hN⟩
  have hF : ∀ F : Facet C.P, ∃ c : Fin 18 → DualNumber ℂ, (∀ r, ∑ i, c i * gt i r = 0) ∧
      (∀ i, C.q i ∈ (F : Set E) → c i = 0) ∧ ∀ i, C.q i ∉ (F : Set E) → IsUnit (c i) := by
    rintro ⟨F, hF⟩
    obtain ⟨T, hT, rfl⟩ := C.exists_circ hE hF
    have hm := (C.isFacet_face hE hT).2
    obtain ⟨c, h1, h2, h3⟩ := exists_lift hT
    exact ⟨c, h1, fun i hi => h2 i ((hm i).1 hi), fun i hi => h3 i (by
      by_contra hn; exact hi ((hm i).2 hn))⟩
  choose c hc hc0 hcu using hF
  choose idx hidx using C.exists_vert
  have hq : ∀ p : Vertex C.P, C.q (idx p) = p := fun p => congrArg Subtype.val (hidx p)
  let φ : MvPolynomial (SlackVar C.P) ℂ →+* DualNumber ℂ :=
    eval₂Hom (algebraMap ℂ (DualNumber ℂ)) fun s => c s.1.2 (idx s.1.1)
  have hX : ∀ s, φ (X s) = c s.1.2 (idx s.1.1) := fun s => eval₂Hom_X' _ _ s
  have hS : ∀ p F, φ (symbolicSlackMatrix C.P p F) = c F (idx p) := by
    intro p F
    by_cases h : (p : E) ∉ (F : Set E)
    · rw [symbolicSlackMatrix, dite_eq_left h, hX]
    · rw [symbolicSlackMatrix, dite_eq_right h, map_zero]
      exact (hc0 F _ (by rw [hq]; exact not_not.1 h)).symm
  have hI : minorIdeal (14 + 2) (symbolicSlackMatrix C.P) ≤ RingHom.ker φ := by
    rw [minorIdeal, Ideal.span_le]
    rintro _ ⟨a, b, rfl⟩
    change φ _ = 0
    rw [RingHom.map_det]
    refine Eq.trans ?_ (minors_zero (fun i F => c F i) hc (idx ∘ a) b)
    exact congrArg Matrix.det (Matrix.ext fun i j => hS _ _)
  have h0 : φ (∏ᶠ s, X s) ^ N * φ (C.f hE) = 0 := by
    rw [← map_pow, ← map_mul]; exact hI hN
  have hu : IsUnit (φ (∏ᶠ s, X s)) := by
    rw [finprod_eq_prod_of_fintype, map_prod]
    refine IsUnit.prod_univ_iff.2 fun s => ?_
    rw [hX]
    exact hcu _ _ (by rw [hq]; exact s.2)
  have h1 := (hu.pow N).mul_right_eq_zero.1 h0
  have hi : ∀ i, idx (C.vert i) = i := fun i => C.q_injective (hq _)
  have he : ∀ i k, φ (C.entry hE i k) = c (C.fac hE k) i := fun i k => by
    rw [entry, hS, hi]
  have hk := fun k => (C.isFacet_face hE (circ_supp k)).2
  have z : ∀ k, ∀ i ∉ supp k, c (C.fac hE k) i = 0 := fun k i h => hc0 _ i ((hk k i).2 h)
  have u : ∀ k, ∀ i ∈ supp k, IsUnit (c (C.fac hE k) i) := fun k i h =>
    hcu _ i fun hm => (hk k i).1 hm h
  refine value_ne (hc (C.fac hE 6)) (z 6) (u 6) (hc (C.fac hE 11)) (z 11) (u 11)
    (hc (C.fac hE 19)) (z 19) (u 19) (hc (C.fac hE 12)) (z 12) (u 12) ?_
  rw [← h1, f]
  simp only [map_pow, map_sub, map_mul, map_ofNat, he]

end Conf

/-- There is a polytope of dimension 14 with 18 vertices and 228 facets whose slack ideal is not a
radical ideal: it contains the square of a polynomial that it does not contain. -/
theorem exists_slackIdeal_not_radical :
    ∃ P : Set (EuclideanSpace ℝ (Fin 14)),
      (∃ s : Finset (EuclideanSpace ℝ (Fin 14)), P = convexHull ℝ (s : Set _)) ∧
      finrank ℝ (vectorSpan ℝ P) = 14 ∧
      (P.extremePoints ℝ).ncard = 18 ∧
      {F | IsFacet P F}.ncard = 228 ∧
      (∃ f, f ^ 2 ∈ slackIdeal P ∧ f ∉ slackIdeal P) ∧
      ¬ (slackIdeal P).IsRadical := by
  classical
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 14)) = 14 := finrank_euclideanSpace_fin
  obtain ⟨C⟩ := exists_conf hE
  refine ⟨C.P, ⟨Finset.univ.image C.q, by simp [Conf.P]⟩, C.finrank_P hE, C.ncard_vertices,
    C.ncard_facets hE, ⟨C.f hE, C.sq_mem hE, C.notMem hE⟩, fun h => ?_⟩
  exact C.notMem hE (h ⟨2, C.sq_mem hE⟩)

end SlackRadical
