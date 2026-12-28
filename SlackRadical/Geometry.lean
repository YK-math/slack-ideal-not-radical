module

public import Mathlib
public import SlackRadical.Defs
public import SlackRadical.Classify

@[expose] public section

open Module

namespace SlackRadical

/-- A configuration of 18 points in `E` whose affine functions, multiplied by `b`, are the linear
relations between the 18 vectors. -/
structure Conf (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  b : Fin 18 → ℝ
  q : Fin 18 → E
  pos : ∀ i, 0 < b i
  rel : ∀ (l : E →ₗ[ℝ] ℝ) (t : ℝ), Rel fun i => b i * (l (q i) + t)
  surj : ∀ v, Rel v → ∃ (l : E →ₗ[ℝ] ℝ) (t : ℝ), ∀ i, v i = b i * (l (q i) + t)
  inj : ∀ (l : E →ₗ[ℝ] ℝ) (t : ℝ), (∀ i, l (q i) + t = 0) → l = 0

/-- The space of relations. -/
def relSpace : Submodule ℝ (Fin 18 → ℝ) where
  carrier := {v | Rel v}
  zero_mem' := fun r => by simp
  add_mem' := by
    intro u v hu hv r
    have := congrArg₂ (· + ·) (hu r) (hv r)
    simpa [add_mul, Finset.sum_add_distrib] using this
  smul_mem' := by
    intro c v hv r
    have := congrArg (c * ·) (hv r)
    simpa [Finset.mul_sum, mul_assoc] using this

theorem finrank_relSpace : finrank ℝ relSpace = 15 := by
  let A : (Fin 18 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun u r => ∑ i, u i * gr i r
      map_add' := fun u w => by ext r; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by ext r; simp [Finset.mul_sum, mul_assoc] }
  have hk : relSpace = LinearMap.ker A := by
    ext v; exact ⟨fun h => funext h, fun h r => congrFun h r⟩
  have hs : LinearMap.range A = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro w
    refine ⟨![w 0, w 1, w 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], funext fun r => ?_⟩
    change ∑ i, _ * gr i r = w r
    rw [sum_supp (T := {0, 1, 2}) fun i hi => ?_]
    · rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      fin_cases r <;> simp [gr, g0]
    · have : (![w 0, w 1, w 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 18 → ℝ) i = 0 := by
        fin_cases i <;> first | rfl | exact absurd (by decide) hi
      rw [this, zero_mul]
  have := LinearMap.finrank_range_add_finrank_ker A
  rw [hs, finrank_top, ← hk] at this
  simp at this
  omega

/-- The rows of the table of relations. -/
noncomputable def relR (i j : Fin 18) : ℝ := rho (rel0 i j)

theorem rel_relR (i : Fin 18) : Rel (relR i) := fun r => by
  have := congrArg rho (rel0_ker i r)
  simpa [map_sum, relR, gr] using this

theorem relR_self (i : Fin 18) : relR i i = 0 := by rw [relR, rel0_self, map_zero]

theorem relR_pos {i j : Fin 18} (h : i ≠ j) : 0 < relR i j := pos_imp (rel0_pos i j h)

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The configuration exists in every space of dimension 14. -/
theorem exists_conf (hE : finrank ℝ E = 14) : Nonempty (Conf E) := by
  let b : Fin 18 → ℝ := relR 0 + relR 1
  have hb : ∀ i, 0 < b i := by
    intro i
    by_cases h0 : 0 = i
    · subst h0
      have := relR_pos (i := 1) (j := 0) (by decide)
      simpa [b, relR_self] using this
    · by_cases h1 : 1 = i
      · subst h1
        have := relR_pos (i := 0) (j := 1) (by decide)
        simpa [b, relR_self] using this
      · exact add_pos (relR_pos h0) (relR_pos h1)
  let bL : relSpace := ⟨b, relSpace.add_mem (rel_relR 0) (rel_relR 1)⟩
  have hbL : bL ≠ 0 := fun h => by
    have := congrFun (congrArg Subtype.val h) 0
    exact (hb 0).ne' this
  obtain ⟨N, hN⟩ := Submodule.exists_isCompl (Submodule.span ℝ {bL})
  have hN14 : finrank ℝ N = 14 := by
    have := Submodule.finrank_add_eq_of_isCompl hN
    rw [finrank_span_singleton hbL, finrank_relSpace] at this
    omega
  have : Module.Free ℝ N := Module.Free.of_divisionRing ℝ N
  have : Module.Finite ℝ N := inferInstance
  let e : N ≃ₗ[ℝ] Dual ℝ E := LinearEquiv.ofFinrankEq _ _ (by rw [hN14, Subspace.dual_finrank_eq, hE])
  let ev : Fin 18 → Dual ℝ (Dual ℝ E) := fun i =>
    (b i)⁻¹ • ((LinearMap.proj i).comp (relSpace.subtype.comp (N.subtype.comp e.symm.toLinearMap)))
  let q : Fin 18 → E := fun i => (evalEquiv ℝ E).symm (ev i)
  have hq : ∀ (l : Dual ℝ E) i, b i * l (q i) = ((e.symm l : relSpace) : Fin 18 → ℝ) i := by
    intro l i
    have : l (q i) = ev i l := apply_evalEquiv_symm_apply (R := ℝ) (M := E) l (ev i)
    rw [this]
    simp only [ev, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul,
      Submodule.subtype_apply, LinearEquiv.coe_toLinearMap]
    rw [mul_inv_cancel_left₀ (hb i).ne']
  have hform : ∀ (l : Dual ℝ E) (t : ℝ), (fun i => b i * (l (q i) + t)) =
      (((e.symm l : relSpace) + t • bL : relSpace) : Fin 18 → ℝ) := by
    intro l t
    ext i
    rw [mul_add, hq]
    simp [bL, mul_comm]
  refine ⟨⟨b, q, hb, fun l t => ?_, fun v hv => ?_, fun l t h => ?_⟩⟩
  · rw [hform]; exact Subtype.property _
  · have : (⟨v, hv⟩ : relSpace) ∈ Submodule.span ℝ {bL} ⊔ N := by rw [hN.sup_eq_top]; trivial
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 this
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨e ⟨z, hz⟩, t, fun i => ?_⟩
    have h1 := congrFun (hform (e ⟨z, hz⟩) t) i
    rw [LinearEquiv.symm_apply_apply] at h1
    refine Eq.trans ?_ h1.symm
    rw [add_comm, hyz]
  · have h1 : (e.symm l : relSpace) + t • bL = 0 := by
      apply Subtype.ext
      rw [← hform]
      ext i
      simp [h i]
    have h2 : (e.symm l : relSpace) ∈ Submodule.span ℝ {bL} := by
      rw [eq_neg_of_add_eq_zero_left h1]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    have h3 : (e.symm l : relSpace) = 0 :=
      (Submodule.disjoint_def.1 hN.disjoint) _ h2 (e.symm l).2
    have h4 : e.symm l = 0 := Subtype.ext h3
    simpa using h4

/-- The part of a convex hull on which a nonnegative affine function vanishes. -/
theorem face_eq {ι : Type*} (q : ι → E) (l : E →ₗ[ℝ] ℝ) (t : ℝ) (h : ∀ i, 0 ≤ l (q i) + t) :
    (∀ x ∈ convexHull ℝ (Set.range q), 0 ≤ l x + t) ∧
    {x ∈ convexHull ℝ (Set.range q) | l x + t = 0} = convexHull ℝ (q '' {i | l (q i) + t = 0}) := by
  set Z := convexHull ℝ (q '' {i | l (q i) + t = 0}) with hZ
  have hK : Convex ℝ {x | 0 ≤ l x + t ∧ (l x + t = 0 → x ∈ Z)} := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ c d hc hd hcd
    have e : l (c • x + d • y) + t = c * (l x + t) + d * (l y + t) := by
      simp only [map_add, map_smul, smul_eq_mul]; linear_combination (-t) * hcd
    have h1 := mul_nonneg hc hx
    have h2 := mul_nonneg hd hy
    refine ⟨by rw [e]; exact add_nonneg h1 h2, fun h0 => ?_⟩
    rw [e] at h0
    have h3 : c * (l x + t) = 0 := by linarith
    have h4 : d * (l y + t) = 0 := by linarith
    rcases eq_or_ne c 0 with rfl | hc0
    · have : d = 1 := by linarith
      subst this
      simpa using hy' (by simpa using h4)
    · rcases eq_or_ne d 0 with rfl | hd0
      · have : c = 1 := by linarith
        subst this
        simpa using hx' (by simpa using h3)
      · exact convex_convexHull ℝ _ (hx' ((mul_eq_zero.1 h3).resolve_left hc0))
          (hy' ((mul_eq_zero.1 h4).resolve_left hd0)) hc hd hcd
  have hs : convexHull ℝ (Set.range q) ⊆ {x | 0 ≤ l x + t ∧ (l x + t = 0 → x ∈ Z)} := by
    refine convexHull_min ?_ hK
    rintro _ ⟨i, rfl⟩
    exact ⟨h i, fun h0 => subset_convexHull ℝ _ ⟨i, h0, rfl⟩⟩
  refine ⟨fun x hx => (hs hx).1, Set.Subset.antisymm (fun x hx => (hs hx.1).2 hx.2) fun x hx =>
    ⟨convexHull_mono (Set.image_subset_range _ _) hx, ?_⟩⟩
  have hc : Convex ℝ {x | l x + t = 0} := by
    intro x hx y hy c d _ _ hcd
    have hx : l x + t = 0 := hx
    have hy : l y + t = 0 := hy
    change l (c • x + d • y) + t = 0
    simp only [map_add, map_smul, smul_eq_mul]
    linear_combination c * hx + d * hy - t * hcd
  exact convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact hi) hc hx

theorem isExposed_face {P : Set E} (l : E →ₗ[ℝ] ℝ) (t : ℝ) (h : ∀ x ∈ P, 0 ≤ l x + t) :
    IsExposed ℝ P {x ∈ P | l x + t = 0} := by
  rintro ⟨x0, hx0, h0⟩
  refine ⟨LinearMap.toContinuousLinearMap (-l), ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, LinearMap.coe_toContinuousLinearMap', LinearMap.neg_apply]
  refine and_congr_right fun hx => ⟨fun hx1 y hy => ?_, fun hx1 => ?_⟩
  · linarith [h y hy]
  · linarith [h x hx, hx1 x0 hx0]

/-- A line in the dual space consists of the multiples of any nonzero element. -/
theorem exists_mul_of_finrank_one {W : Submodule ℝ (Dual ℝ E)} (h : finrank ℝ W = 1)
    {l : Dual ℝ E} (hl : l ∈ W) (h0 : l ≠ 0) {l2 : Dual ℝ E} (h2 : l2 ∈ W) : ∃ c : ℝ, c • l = l2 := by
  have hne : (⟨l, hl⟩ : W) ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨l, hl⟩ : W) hne).1 h ⟨l2, h2⟩
  exact ⟨c, congrArg Subtype.val hc⟩

theorem finrank_one_of_exists {W : Submodule ℝ (Dual ℝ E)} {l : Dual ℝ E} (hl : l ∈ W)
    (h0 : l ≠ 0) (h : ∀ l2 ∈ W, ∃ c : ℝ, c • l = l2) : finrank ℝ W = 1 := by
  have hne : (⟨l, hl⟩ : W) ≠ 0 := fun h => h0 (congrArg Subtype.val h)
  refine (finrank_eq_one_iff_of_ne_zero' (⟨l, hl⟩ : W) hne).2 ?_
  rintro ⟨l2, h2⟩
  obtain ⟨c, hc⟩ := h l2 h2
  exact ⟨c, Subtype.ext hc⟩

namespace Conf

variable (C : Conf E)

/-- The polytope. -/
def P : Set E := convexHull ℝ (Set.range C.q)

/-- The face with vertices outside `T`. -/
def face (T : Finset (Fin 18)) : Set E := convexHull ℝ (C.q '' {i | i ∉ T})

theorem q_mem (i : Fin 18) : C.q i ∈ C.P := subset_convexHull ℝ _ ⟨i, rfl⟩

theorem exists_support (i : Fin 18) : ∃ (l : E →ₗ[ℝ] ℝ) (t : ℝ), l (C.q i) + t = 0 ∧
    ∀ j, i ≠ j → 0 < l (C.q j) + t := by
  obtain ⟨l, t, h⟩ := C.surj _ (rel_relR i)
  refine ⟨l, t, ?_, fun j hj => ?_⟩
  · have := h i
    rw [relR_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (C.pos i).ne'
  · have := h j
    have hp := relR_pos hj
    rw [this] at hp
    exact (mul_pos_iff_of_pos_left (C.pos j)).1 hp

theorem q_injective : Function.Injective C.q := by
  intro i j h
  by_contra hn
  obtain ⟨l, t, h0, h1⟩ := C.exists_support i
  have := h1 j hn
  rw [← h, h0] at this
  exact lt_irrefl _ this

theorem q_extreme (i : Fin 18) : C.q i ∈ C.P.extremePoints ℝ := by
  obtain ⟨l, t, h0, h1⟩ := C.exists_support i
  have hn : ∀ j, 0 ≤ l (C.q j) + t := fun j => by
    rcases eq_or_ne i j with rfl | h
    · exact h0.ge
    · exact (h1 j h).le
  obtain ⟨ha, hb⟩ := face_eq C.q l t hn
  have hs : {j | l (C.q j) + t = 0} = {i} := by
    ext j
    refine ⟨fun hj => ?_, fun hj => by rw [Set.mem_singleton_iff.1 hj]; exact h0⟩
    by_contra hne
    exact (h1 j (Ne.symm hne)).ne' hj
  rw [hs, Set.image_singleton, convexHull_singleton] at hb
  have := (isExposed_face (P := C.P) l t ha).isExtreme
  rw [P, hb] at this
  exact isExtreme_singleton.1 this

theorem extremePoints_eq : C.P.extremePoints ℝ = Set.range C.q :=
  Set.Subset.antisymm extremePoints_convexHull_subset (by rintro _ ⟨i, rfl⟩; exact C.q_extreme i)

theorem mem_annihilator {F : Set E} {l : Dual ℝ E} :
    l ∈ (vectorSpan ℝ F).dualAnnihilator ↔ ∀ x ∈ F, ∀ y ∈ F, l x = l y := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h x hx y hy
    have := h _ (vsub_mem_vectorSpan ℝ hx hy)
    rw [vsub_eq_sub, map_sub] at this
    exact sub_eq_zero.1 this
  · intro h w hw
    have : vectorSpan ℝ F ≤ LinearMap.ker l := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp [h x hx y hy]
    exact this hw

theorem finrank_P (hE : finrank ℝ E = 14) : finrank ℝ (vectorSpan ℝ C.P) = 14 := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (vectorSpan ℝ C.P)
  have : (vectorSpan ℝ C.P).dualAnnihilator = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro l hl
    rw [mem_annihilator] at hl
    exact C.inj l (-l (C.q 0)) fun i => by rw [hl _ (C.q_mem i) _ (C.q_mem 0)]; ring
  rw [this, finrank_bot, hE] at h
  omega

theorem isFacet_face (hE : finrank ℝ E = 14) {T : Finset (Fin 18)} (hT : Circ T) :
    IsFacet C.P (C.face T) ∧ ∀ i, C.q i ∈ C.face T ↔ i ∉ T := by
  have hc := hT.card_le
  obtain ⟨v, hv, hp, h0, hne, hm⟩ := hT
  obtain ⟨l, t, hl⟩ := C.surj v hv
  have z : ∀ i, l (C.q i) + t = 0 ↔ i ∉ T := fun i => by
    constructor
    · intro h hi
      have := hp i hi
      rw [hl i, h, mul_zero] at this
      exact lt_irrefl _ this
    · intro hi
      have := h0 i hi
      rw [hl i] at this
      exact (mul_eq_zero.1 this).resolve_left (C.pos i).ne'
  have hn : ∀ i, 0 ≤ l (C.q i) + t := fun i => by
    by_cases hi : i ∈ T
    · have := hp i hi
      rw [hl i] at this
      exact ((mul_pos_iff_of_pos_left (C.pos i)).1 this).le
    · exact ((z i).2 hi).ge
  obtain ⟨ha, hb⟩ := face_eq C.q l t hn
  have hs : {i | l (C.q i) + t = 0} = {i | i ∉ T} := Set.ext z
  rw [hs] at hb
  have hf : C.face T = {x ∈ C.P | l x + t = 0} := hb.symm
  have hmem : ∀ i, C.q i ∈ C.face T ↔ i ∉ T := fun i => by
    rw [hf, ← z i]; exact and_iff_right (C.q_mem i)
  obtain ⟨i0, hi0⟩ : ∃ i, i ∉ T := by
    by_contra hall
    push Not at hall
    have : T = Finset.univ := Finset.eq_univ_iff_forall.2 hall
    rw [this] at hc
    simp at hc
  refine ⟨⟨⟨C.q i0, (hmem i0).2 hi0⟩, by rw [hf]; exact isExposed_face l t ha, ?_⟩, hmem⟩
  have hann : finrank ℝ (vectorSpan ℝ (C.face T)).dualAnnihilator = 1 := by
    have hla : l ∈ (vectorSpan ℝ (C.face T)).dualAnnihilator := by
      rw [mem_annihilator, hf]
      intro x hx y hy
      linarith [hx.2, hy.2]
    refine finrank_one_of_exists hla ?_ ?_
    · intro hl0
      obtain ⟨i, hi⟩ := hne
      have h1 := (z i0).2 hi0
      rw [hl0] at h1
      exact (z i).1 (by rw [hl0]; exact h1) hi
    · intro l2 hl2
      rw [mem_annihilator] at hl2
      obtain ⟨c, hcc⟩ := hm _ (C.rel l2 (-l2 (C.q i0))) fun i hi => by
        rw [hl2 _ ((hmem i).2 hi) _ ((hmem i0).2 hi0)]; ring
      refine ⟨c, ?_⟩
      have : l2 - c • l = 0 := C.inj _ (-l2 (C.q i0) - c * t) fun i => by
        have h1 := hcc i
        simp only [hl i] at h1
        have h2 : C.b i * ((l2 - c • l) (C.q i) + (-l2 (C.q i0) - c * t)) = 0 := by
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          linear_combination h1
        exact (mul_eq_zero.1 h2).resolve_left (C.pos i).ne'
      exact (sub_eq_zero.1 this).symm
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (vectorSpan ℝ (C.face T))
  rw [hann, hE] at h
  rw [C.finrank_P hE]
  exact h

theorem exists_circ (hE : finrank ℝ E = 14) {F : Set E} (hF : IsFacet C.P F) :
    ∃ T, Circ T ∧ F = C.face T := by
  obtain ⟨⟨x0, hx0⟩, hex, hd⟩ := hF
  obtain ⟨m, hm⟩ := hex ⟨x0, hx0⟩
  have hx0' := hx0
  rw [hm] at hx0'
  let l : E →ₗ[ℝ] ℝ := -(m : E →ₗ[ℝ] ℝ)
  have hlm : ∀ x, l x = -m x := fun x => rfl
  let t : ℝ := m x0
  have hn : ∀ x ∈ C.P, 0 ≤ l x + t := fun x hx => by
    rw [hlm]; linarith [hx0'.2 x hx]
  have hF : F = {x ∈ C.P | l x + t = 0} := by
    rw [hm]
    ext x
    refine and_congr_right fun hx => ⟨fun h => ?_, fun h y hy => ?_⟩
    · rw [hlm]; linarith [h x0 hx0'.1, hx0'.2 x hx]
    · rw [hlm] at h; linarith [hx0'.2 y hy]
  let T : Finset (Fin 18) := Finset.univ.filter fun i => l (C.q i) + t ≠ 0
  have hT : ∀ i, i ∉ T ↔ l (C.q i) + t = 0 := fun i => by simp [T]
  have hface : F = C.face T := by
    rw [hF, face, show {i | i ∉ T} = {i | l (C.q i) + t = 0} from Set.ext hT]
    exact (face_eq C.q l t fun i => hn _ (C.q_mem i)).2
  rw [C.finrank_P hE] at hd
  have hann : finrank ℝ (vectorSpan ℝ F).dualAnnihilator = 1 := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (vectorSpan ℝ F)
    omega
  have hla : l ∈ (vectorSpan ℝ F).dualAnnihilator := by
    rw [mem_annihilator, hF]
    intro x hx y hy
    linarith [hx.2, hy.2]
  have hl0 : l ≠ 0 := by
    intro h
    have ht : t = 0 := by
      have : l x0 + t = 0 := by rw [hF] at hx0; exact hx0.2
      simpa [h] using this
    have : F = C.P := by
      rw [hF, h, ht]; ext x; simp
    rw [this, C.finrank_P hE] at hd
    omega
  have hqF : ∀ i, i ∉ T → C.q i ∈ F := fun i hi => by
    rw [hF]; exact ⟨C.q_mem i, (hT i).1 hi⟩
  refine ⟨T, ⟨fun i => C.b i * (l (C.q i) + t), C.rel l t, fun i hi => ?_, fun i hi => ?_, ?_,
    fun u hu hu0 => ?_⟩, hface⟩
  · refine mul_pos (C.pos i) (lt_of_le_of_ne (hn _ (C.q_mem i)) (Ne.symm ?_))
    exact fun h => (hT i).2 h hi
  · change C.b i * (l (C.q i) + t) = 0
    rw [(hT i).1 hi, mul_zero]
  · by_contra hem
    have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.1 hem
    exact hl0 (C.inj l t fun i => (hT i).1 (by simp [he]))
  · obtain ⟨l2, t2, h2⟩ := C.surj u hu
    have hz : ∀ i, i ∉ T → l2 (C.q i) + t2 = 0 := fun i hi => by
      have := hu0 i hi
      rw [h2 i] at this
      exact (mul_eq_zero.1 this).resolve_left (C.pos i).ne'
    have hz' : ∀ x ∈ F, l2 x + t2 = 0 := by
      have hc : Convex ℝ {x | l2 x + t2 = 0} := by
        intro x hx y hy c d _ _ hcd
        have hx : l2 x + t2 = 0 := hx
        have hy : l2 y + t2 = 0 := hy
        change l2 (c • x + d • y) + t2 = 0
        simp only [map_add, map_smul, smul_eq_mul]
        linear_combination c * hx + d * hy - t2 * hcd
      rw [hface]
      exact convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact hz i hi) hc
    have hl2 : l2 ∈ (vectorSpan ℝ F).dualAnnihilator := by
      rw [mem_annihilator]
      intro x hx y hy
      linarith [hz' x hx, hz' y hy]
    obtain ⟨c, hc⟩ := exists_mul_of_finrank_one hann hla hl0 hl2
    have h3 : t2 = c * t := by
      have a := hz' x0 hx0
      have b : l x0 + t = 0 := by rw [hF] at hx0; exact hx0.2
      rw [← hc, LinearMap.smul_apply, smul_eq_mul] at a
      linear_combination a - c * b
    refine ⟨c, fun i => ?_⟩
    rw [h2 i, ← hc, h3, LinearMap.smul_apply, smul_eq_mul]
    ring

end Conf

end SlackRadical
