module

public import Mathlib
public import SlackRadical.Config

@[expose] public section

namespace SlackRadical

/-- The embedding of `ℤ[√2]` in the real numbers. -/
noncomputable def rho : ℤ√2 →+* ℝ := Zsqrtd.toReal (by norm_num)

theorem rho_apply (u : ℤ√2) : rho u = u.re + u.im * √2 := by
  simp [rho, Zsqrtd.toReal, Zsqrtd.lift]

theorem rho_injective : Function.Injective rho := by
  refine Zsqrtd.toReal_injective _ fun n h => ?_
  have h2 : (2 : ℤ) = n * n := h
  have h3 : n < 2 := by nlinarith
  have h4 : -2 < n := by nlinarith
  interval_cases n <;> omega

theorem rho_eq_zero {u : ℤ√2} : rho u = 0 ↔ u = 0 := map_eq_zero_iff rho rho_injective

theorem pos_imp {u : ℤ√2} (h : pos u = true) : 0 < rho u := by
  have s2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have s0 : 0 < √(2 : ℝ) := by positivity
  rw [rho_apply]
  simp only [pos, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : (0 : ℝ) < u.re := by exact_mod_cast h1
    have h2' : 2 * (u.im : ℝ) ^ 2 < (u.re : ℝ) ^ 2 := by exact_mod_cast h2
    have : |(u.im : ℝ) * √2| < u.re := abs_lt_of_sq_lt_sq (by rw [mul_pow, s2]; linarith) h1'.le
    linarith [neg_abs_le ((u.im : ℝ) * √2)]
  · have h1' : (0 : ℝ) < u.im := by exact_mod_cast h1
    have h2' : (u.re : ℝ) ^ 2 < 2 * (u.im : ℝ) ^ 2 := by exact_mod_cast h2
    have : |(u.re : ℝ)| < u.im * √2 := abs_lt_of_sq_lt_sq (by rw [mul_pow, s2]; linarith)
      (by positivity)
    linarith [neg_abs_le (u.re : ℝ)]

theorem pos_or (u : ℤ√2) (h : u ≠ 0) : pos u = true ∨ pos (-u) = true := by
  have key : u.re ^ 2 ≠ 2 * u.im ^ 2 := by
    intro e
    apply h
    rw [← rho_eq_zero, ← sq_eq_zero_iff, ← sq_eq_zero_iff]
    have s2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have e' : (u.re : ℝ) ^ 2 = 2 * (u.im : ℝ) ^ 2 := by exact_mod_cast e
    by_contra hne
    have hn : (rho u) ≠ 0 := fun h0 => hne (by rw [h0]; norm_num)
    have hst : rho (star u) = 0 := by
      have : rho u * rho (star u) = 0 := by
        rw [rho_apply, rho_apply]; simp only [Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg]; linear_combination e' - (u.im : ℝ) ^ 2 * s2
      exact (mul_eq_zero.1 this).resolve_left hn
    have : star u = 0 := rho_eq_zero.1 hst
    exact hn (rho_eq_zero.2 (star_eq_zero.1 this))
  simp only [pos, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Zsqrtd.re_neg, Zsqrtd.im_neg,
    neg_sq]
  rcases lt_or_gt_of_ne key with h1 | h1
  · have : u.im ≠ 0 := by rintro h0; rw [h0] at h1; nlinarith [sq_nonneg u.re]
    rcases lt_or_gt_of_ne this with h2 | h2
    · exact Or.inr (Or.inr ⟨by omega, h1⟩)
    · exact Or.inl (Or.inr ⟨h2, h1⟩)
  · have : u.re ≠ 0 := by rintro h0; rw [h0] at h1; nlinarith [sq_nonneg u.im]
    rcases lt_or_gt_of_ne this with h2 | h2
    · exact Or.inr (Or.inl ⟨by omega, h1⟩)
    · exact Or.inl (Or.inl ⟨h2, h1⟩)

theorem pos_of {u : ℤ√2} (h : 0 < rho u) : pos u = true := by
  refine (pos_or u fun h0 => by simp [h0] at h).resolve_right fun h1 => ?_
  have := pos_imp h1
  rw [map_neg] at this
  linarith

/-- The 18 real vectors. -/
noncomputable def gr (i : Fin 18) (r : Fin 3) : ℝ := rho (g0 i r)

/-- The linear relations between the 18 vectors. -/
def Rel (v : Fin 18 → ℝ) : Prop := ∀ r, ∑ i, v i * gr i r = 0

/-- `T` is a positive circuit: it is the support of a nonnegative relation, and all relations
supported in `T` are multiples of that one. -/
def Circ (T : Finset (Fin 18)) : Prop :=
  ∃ v, Rel v ∧ (∀ i ∈ T, 0 < v i) ∧ (∀ i ∉ T, v i = 0) ∧ T.Nonempty ∧
    ∀ u, Rel u → (∀ i ∉ T, u i = 0) → ∃ t : ℝ, ∀ i, u i = t * v i

theorem sum_supp {M : Type*} [AddCommMonoid M] {T : Finset (Fin 18)} {f : Fin 18 → M}
    (h : ∀ i ∉ T, f i = 0) : ∑ i, f i = ∑ i ∈ T, f i :=
  (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h i hi).symm

theorem rho_det3 (i j k : Fin 18) : rho (det3 (g0 i) (g0 j) (g0 k)) = det3 (gr i) (gr j) (gr k) := by
  simp [det3, gr]

theorem rho_cr (e : Fin 3) (i j : Fin 18) : rho (cr e (g0 i) (g0 j)) = cr e (gr i) (gr j) := by
  fin_cases e <;> simp [cr, gr]

theorem same3_iff {p q r : ℤ√2} : same3 p q r = true ↔ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    0 < s * rho p ∧ 0 < s * rho q ∧ 0 < s * rho r := by
  constructor
  · intro h
    simp only [same3, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨1, Or.inl rfl, by simpa using pos_imp h1, by simpa using pos_imp h2,
        by simpa using pos_imp h3⟩
    · exact ⟨-1, Or.inr rfl, by simpa using pos_imp h1, by simpa using pos_imp h2,
        by simpa using pos_imp h3⟩
  · rintro ⟨s, rfl | rfl, h1, h2, h3⟩
    · simp only [one_mul] at h1 h2 h3
      simp [same3, pos_of h1, pos_of h2, pos_of h3]
    · rw [neg_one_mul, ← map_neg] at h1 h2 h3
      simp [same3, pos_of h1, pos_of h2, pos_of h3]

/-! ### Relations with small support -/

theorem rel_two {v : Fin 18 → ℝ} {i j : Fin 18} (hij : i ≠ j)
    (h : ∀ l ∉ ({i, j} : Finset (Fin 18)), v l = 0) :
    Rel v ↔ ∀ r, v i * gr i r + v j * gr j r = 0 := by
  refine forall_congr' fun r => ?_
  rw [sum_supp (T := {i, j}) fun l hl => by rw [h l hl, zero_mul], Finset.sum_pair hij]

theorem rel_three {v : Fin 18 → ℝ} {i j k : Fin 18} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ∀ l ∉ ({i, j, k} : Finset (Fin 18)), v l = 0) :
    Rel v ↔ ∀ r, v i * gr i r + v j * gr j r + v k * gr k r = 0 := by
  refine forall_congr' fun r => ?_
  rw [sum_supp (T := {i, j, k}) fun l hl => by rw [h l hl, zero_mul],
    Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, add_assoc]

theorem rel_four {v : Fin 18 → ℝ} {i j k l : Fin 18} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (h : ∀ m ∉ ({i, j, k, l} : Finset (Fin 18)), v m = 0) :
    Rel v ↔ ∀ r, v i * gr i r + v j * gr j r + v k * gr k r + v l * gr l r = 0 := by
  refine forall_congr' fun r => ?_
  rw [sum_supp (T := {i, j, k, l}) fun m hm => by rw [h m hm, zero_mul],
    Finset.sum_insert (by simp [hij, hik, hil]), Finset.sum_insert (by simp [hjk, hjl]),
    Finset.sum_pair hkl, add_assoc, add_assoc]

/-! ### The tests are sufficient -/

theorem circ_two {i j : Fin 18} (hij : i ≠ j) (h : test2 i j = true) : Circ {i, j} := by
  have hg : ∀ r, gr i r = -gr j r := fun r => by
    have : g0 i = -g0 j := by simpa [test2] using h
    simp [gr, this]
  let v : Fin 18 → ℝ := fun l => if l = i then 1 else if l = j then 1 else 0
  have vi : v i = 1 := by simp [v]
  have vj : v j = 1 := by simp [v]
  have v0 : ∀ l ∉ ({i, j} : Finset (Fin 18)), v l = 0 := fun l hl => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [v, hl]
  refine ⟨v, (rel_two hij v0).2 fun r => by rw [vi, vj, hg]; ring, ?_, v0, by simp, fun u hu hu0 => ?_⟩
  · intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp [vi, vj]
  · have hr := (rel_two hij hu0).1 hu
    obtain ⟨r, hr0⟩ : ∃ r, g0 j r ≠ 0 := by
      by_contra hn; push Not at hn; exact g0_ne j (funext hn)
    have hr1 : gr j r ≠ 0 := fun h0 => hr0 (rho_eq_zero.1 h0)
    have e : u i = u j := by
      refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right hr1)
      have := hr r; rw [hg] at this; linarith
    refine ⟨u i, fun l => ?_⟩
    by_cases hl : l ∈ ({i, j} : Finset (Fin 18))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · rw [vi, mul_one]
      · rw [vj, mul_one, e]
    · rw [hu0 l hl, v0 l hl, mul_zero]

theorem circ_three {i j k : Fin 18} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : test3 i j k = true) : Circ {i, j, k} := by
  simp only [test3, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hd, e, he⟩ := h
  obtain ⟨s, hs, h1, h2, h3⟩ := same3_iff.1 he
  have hd' : det3 (gr i) (gr j) (gr k) = 0 := by rw [← rho_det3, hd, map_zero]
  rw [rho_cr] at h1 h2 h3
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  set p := cr e (gr j) (gr k)
  set q := cr e (gr k) (gr i)
  set t := cr e (gr i) (gr j)
  let v : Fin 18 → ℝ := fun l => if l = i then s * p else if l = j then s * q else if l = k then s * t else 0
  have vi : v i = s * p := by simp [v]
  have vj : v j = s * q := by simp [v, hij.symm]
  have vk : v k = s * t := by simp [v, hik.symm, hjk.symm]
  have v0 : ∀ l ∉ ({i, j, k} : Finset (Fin 18)), v l = 0 := fun l hl => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [v, hl]
  refine ⟨v, (rel_three hij hik hjk v0).2 fun r => ?_, ?_, v0, by simp, fun u hu hu0 => ?_⟩
  · rw [vi, vj, vk]
    have : p * gr i r + q * gr j r + t * gr k r = if r = e then det3 (gr i) (gr j) (gr k) else 0 := by
      fin_cases e <;> fin_cases r <;> simp [p, q, t, cr, det3] <;> ring
    rw [hd', ite_self] at this
    linear_combination s * this
  · intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · rw [vi]; exact h1
    · rw [vj]; exact h2
    · rw [vk]; exact h3
  · have hr := (rel_three hij hik hjk hu0).1 hu
    have a0 := hr 0; have a1 := hr 1; have a2 := hr 2
    have ht : s * t ≠ 0 := h3.ne'
    have c1 : u i * t = u k * p := by
      fin_cases e <;> simp only [p, t, cr] <;> simp
      · linear_combination gr j 2 * a1 - gr j 1 * a2
      · linear_combination gr j 0 * a2 - gr j 2 * a0
      · linear_combination gr j 1 * a0 - gr j 0 * a1
    have c2 : u j * t = u k * q := by
      fin_cases e <;> simp only [q, t, cr] <;> simp
      · linear_combination gr i 1 * a2 - gr i 2 * a1
      · linear_combination gr i 2 * a0 - gr i 0 * a2
      · linear_combination gr i 0 * a1 - gr i 1 * a0
    refine ⟨u k / (s * t), fun l => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    by_cases hl : l ∈ ({i, j, k} : Finset (Fin 18))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · rw [vi]; linear_combination s * c1
      · rw [vj]; linear_combination s * c2
      · rw [vk]
    · rw [hu0 l hl, v0 l hl]; ring

theorem circ_four {i j k l : Fin 18} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (h : test4 i j k l = true) : Circ {i, j, k, l} := by
  simp only [test4, Bool.and_eq_true] at h
  obtain ⟨he, hf⟩ := h
  obtain ⟨s, hs, h1, h2, h3⟩ := same3_iff.1 he
  obtain ⟨s', hs', h2', h3', h4⟩ := same3_iff.1 hf
  have hss : s' = s := by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first | rfl | (exfalso; linarith)
  subst hss
  simp only [map_neg, rho_det3] at h1 h2 h3 h4
  set p := det3 (gr j) (gr k) (gr l)
  set q := det3 (gr i) (gr k) (gr l)
  set t := det3 (gr i) (gr j) (gr l)
  set w := det3 (gr i) (gr j) (gr k)
  let v : Fin 18 → ℝ := fun m => if m = i then s' * p else if m = j then s' * -q else
    if m = k then s' * t else if m = l then s' * -w else 0
  have vi : v i = s' * p := by simp [v]
  have vj : v j = s' * -q := by simp [v, hij.symm]
  have vk : v k = s' * t := by simp [v, hik.symm, hjk.symm]
  have vl : v l = s' * -w := by simp [v, hil.symm, hjl.symm, hkl.symm]
  have v0 : ∀ m ∉ ({i, j, k, l} : Finset (Fin 18)), v m = 0 := fun m hm => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [v, hm]
  refine ⟨v, (rel_four hij hik hil hjk hjl hkl v0).2 fun r => ?_, ?_, v0, by simp,
    fun u hu hu0 => ?_⟩
  · rw [vi, vj, vk, vl]
    fin_cases r <;> simp [p, q, t, w, det3] <;> ring
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · rw [vi]; exact h1
    · rw [vj]; exact h2
    · rw [vk]; exact h3
    · rw [vl]; exact h4
  · have hr := (rel_four hij hik hil hjk hjl hkl hu0).1 hu
    have a0 := hr 0; have a1 := hr 1; have a2 := hr 2
    have ht : s' * -w ≠ 0 := h4.ne'
    have c1 : u i * -w = u l * p := by
      simp only [w, p, det3]
      linear_combination -(gr j 1 * gr k 2 - gr j 2 * gr k 1) * a0
        + (gr j 0 * gr k 2 - gr j 2 * gr k 0) * a1 - (gr j 0 * gr k 1 - gr j 1 * gr k 0) * a2
    have c2 : u j * -w = u l * -q := by
      simp only [w, q, det3]
      linear_combination (gr i 1 * gr k 2 - gr i 2 * gr k 1) * a0
        - (gr i 0 * gr k 2 - gr i 2 * gr k 0) * a1 + (gr i 0 * gr k 1 - gr i 1 * gr k 0) * a2
    have c3 : u k * -w = u l * t := by
      simp only [w, t, det3]
      linear_combination -(gr i 1 * gr j 2 - gr i 2 * gr j 1) * a0
        + (gr i 0 * gr j 2 - gr i 2 * gr j 0) * a1 - (gr i 0 * gr j 1 - gr i 1 * gr j 0) * a2
    refine ⟨u l / (s' * -w), fun m => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    by_cases hm : m ∈ ({i, j, k, l} : Finset (Fin 18))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · rw [vi]; linear_combination s' * c1
      · rw [vj]; linear_combination s' * c2
      · rw [vk]; linear_combination s' * c3
      · rw [vl]
    · rw [hu0 m hm, v0 m hm]; ring

end SlackRadical
