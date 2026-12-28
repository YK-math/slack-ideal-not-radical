module

public import Mathlib
public import SlackRadical.Circuit

@[expose] public section

namespace SlackRadical

theorem sorted_two {T : Finset (Fin 18)} (h : T.card = 2) : ∃ i j, i < j ∧ T = {i, j} := by
  obtain ⟨f, rfl⟩ : ∃ f : Fin 2 ↪o Fin 18, Finset.univ.image f = T :=
    ⟨T.orderEmbOfFin h, Finset.image_orderEmbOfFin_univ T h⟩
  refine ⟨f 0, f 1, f.lt_iff_lt.2 (by decide), ?_⟩
  ext x; simp [Fin.exists_fin_succ, eq_comm]

theorem sorted_three {T : Finset (Fin 18)} (h : T.card = 3) :
    ∃ i j k, (i < j ∧ j < k) ∧ T = {i, j, k} := by
  obtain ⟨f, rfl⟩ : ∃ f : Fin 3 ↪o Fin 18, Finset.univ.image f = T :=
    ⟨T.orderEmbOfFin h, Finset.image_orderEmbOfFin_univ T h⟩
  refine ⟨f 0, f 1, f 2, ⟨f.lt_iff_lt.2 (by decide), f.lt_iff_lt.2 (by decide)⟩, ?_⟩
  ext x; simp [Fin.exists_fin_succ, eq_comm]

theorem sorted_four {T : Finset (Fin 18)} (h : T.card = 4) :
    ∃ i j k l, (i < j ∧ j < k ∧ k < l) ∧ T = {i, j, k, l} := by
  obtain ⟨f, rfl⟩ : ∃ f : Fin 4 ↪o Fin 18, Finset.univ.image f = T :=
    ⟨T.orderEmbOfFin h, Finset.image_orderEmbOfFin_univ T h⟩
  refine ⟨f 0, f 1, f 2, f 3, ⟨f.lt_iff_lt.2 (by decide), f.lt_iff_lt.2 (by decide),
    f.lt_iff_lt.2 (by decide)⟩, ?_⟩
  ext x; simp [Fin.exists_fin_succ, eq_comm]

/-- Removing one element from a positive circuit leaves independent vectors. -/
theorem Circ.indep {T : Finset (Fin 18)} (h : Circ T) {l : Fin 18} (hl : l ∈ T) {u : Fin 18 → ℝ}
    (hu : Rel u) (h0 : ∀ i ∉ T, u i = 0) (hul : u l = 0) : u = 0 := by
  obtain ⟨v, -, hv, hv0, -, hm⟩ := h
  obtain ⟨t, ht⟩ := hm u hu h0
  have : t = 0 := by
    have := ht l; rw [hul] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (hv l hl).ne'
  ext i; rw [ht i, this]; simp

theorem Circ.card_le {T : Finset (Fin 18)} (h : Circ T) : T.card ≤ 4 := by
  by_contra hn
  push Not at hn
  obtain ⟨l, hl⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  let A : (↥(T.erase l) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun u r => ∑ i, u i * gr i r
      map_add' := fun u w => by ext r; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by ext r; simp [Finset.mul_sum, mul_assoc] }
  have hA : LinearMap.ker A ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin,
      Finset.card_erase_of_mem hl]
    omega)
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hA
  apply hu0
  let w : Fin 18 → ℝ := fun i => if hi : i ∈ T.erase l then u ⟨i, hi⟩ else 0
  have hw : w = 0 := by
    refine h.indep hl (fun r => ?_) (fun i hi => ?_) ?_
    · rw [sum_supp (T := T.erase l) fun i hi => by simp only [w, dite_eq_right hi, zero_mul],
        ← Finset.sum_coe_sort]
      have := congrFun (LinearMap.mem_ker.1 hu) r
      rw [← show (A u) r = 0 from this]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, dite_eq_left i.2]
    · exact dite_eq_right fun h' => hi (Finset.mem_of_mem_erase h')
    · exact dite_eq_right (Finset.notMem_erase l T)
  ext i
  have := congrFun hw i
  simpa only [w, dite_eq_left i.2, Pi.zero_apply] using this

/-- Two of the vectors of a positive circuit with at least three elements are independent. -/
theorem Circ.cr_ne {T : Finset (Fin 18)} (h : Circ T) {i j k : Fin 18} (hi : i ∈ T) (hj : j ∈ T)
    (hk : k ∈ T) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ∃ e, cr e (g0 i) (g0 j) ≠ 0 := by
  by_contra hn
  push Not at hn
  have hg := cr_zero i j hij hn
  let u : Fin 18 → ℝ := fun l => if l = i ∨ l = j then 1 else 0
  have h0 : ∀ l ∉ ({i, j} : Finset (Fin 18)), u l = 0 := fun l hl => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    exact ite_eq_right hl
  have : u = 0 := h.indep hk ((rel_two hij h0).2 fun r => by simp [u, gr, hg])
    (fun l hl => h0 l fun h' => hl (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h'
      rcases h' with rfl | rfl <;> assumption)) (by simp [u, hik.symm, hjk.symm])
  have := congrFun this i
  simp [u] at this

theorem sign_of {d s : ℝ} (hd : d ≠ 0) (hs : 0 < s) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * (d / s) := by
  rcases lt_or_gt_of_ne hd with h | h
  · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, ← neg_div]; exact div_pos (by linarith) hs⟩
  · exact ⟨1, Or.inl rfl, by rw [one_mul]; exact div_pos h hs⟩

theorem test2_of {i j : Fin 18} (hij : i ≠ j) (h : Circ {i, j}) : test2 i j = true := by
  obtain ⟨v, hr, hp, h0, -, -⟩ := h
  have hr := (rel_two hij h0).1 hr
  have pi := hp i (by simp)
  have : ∀ e, cr e (g0 i) (g0 j) = 0 := fun e => by
    rw [← rho_eq_zero, rho_cr]
    refine (mul_eq_zero.1 ?_).resolve_left pi.ne'
    have a0 := hr 0; have a1 := hr 1; have a2 := hr 2
    fin_cases e
    · change v i * (gr i 1 * gr j 2 - gr i 2 * gr j 1) = 0
      linear_combination gr j 2 * a1 - gr j 1 * a2
    · change v i * (gr i 2 * gr j 0 - gr i 0 * gr j 2) = 0
      linear_combination gr j 0 * a2 - gr j 2 * a0
    · change v i * (gr i 0 * gr j 1 - gr i 1 * gr j 0) = 0
      linear_combination gr j 1 * a0 - gr j 0 * a1
  simpa [test2] using cr_zero i j hij this

theorem test3_of {i j k : Fin 18} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : Circ {i, j, k}) : test3 i j k = true := by
  obtain ⟨e, he⟩ := h.cr_ne (i := i) (j := j) (k := k) (by simp) (by simp) (by simp) hij hik hjk
  obtain ⟨v, hr, hp, h0, -, -⟩ := h
  have hr := (rel_three hij hik hjk h0).1 hr
  have pi := hp i (by simp)
  have pj := hp j (by simp)
  have pk := hp k (by simp)
  have a0 := hr 0; have a1 := hr 1; have a2 := hr 2
  simp only [test3, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rw [← rho_eq_zero, rho_det3]
    refine (mul_eq_zero.1 ?_).resolve_left pi.ne'
    simp only [det3]
    linear_combination (gr j 1 * gr k 2 - gr j 2 * gr k 1) * a0
      - (gr j 0 * gr k 2 - gr j 2 * gr k 0) * a1 + (gr j 0 * gr k 1 - gr j 1 * gr k 0) * a2
  · have hd : cr e (gr i) (gr j) ≠ 0 := by rw [← rho_cr]; exact fun h => he (rho_eq_zero.1 h)
    have c1 : cr e (gr j) (gr k) = v i * (cr e (gr i) (gr j) / v k) := by
      field_simp
      fin_cases e <;> simp only [cr] <;> simp
      · linear_combination -gr j 2 * a1 + gr j 1 * a2
      · linear_combination -gr j 0 * a2 + gr j 2 * a0
      · linear_combination -gr j 1 * a0 + gr j 0 * a1
    have c2 : cr e (gr k) (gr i) = v j * (cr e (gr i) (gr j) / v k) := by
      field_simp
      fin_cases e <;> simp only [cr] <;> simp
      · linear_combination -gr i 1 * a2 + gr i 2 * a1
      · linear_combination -gr i 2 * a0 + gr i 0 * a2
      · linear_combination -gr i 0 * a1 + gr i 1 * a0
    have c3 : cr e (gr i) (gr j) = v k * (cr e (gr i) (gr j) / v k) := by field_simp
    obtain ⟨s, hs, hsp⟩ := sign_of hd pk
    refine ⟨e, same3_iff.2 ⟨s, hs, ?_, ?_, ?_⟩⟩
    · rw [rho_cr, c1, mul_left_comm]; exact mul_pos pi hsp
    · rw [rho_cr, c2, mul_left_comm]; exact mul_pos pj hsp
    · rw [rho_cr, c3, mul_left_comm]; exact mul_pos pk hsp

theorem test4_of {i j k l : Fin 18} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (h : Circ {i, j, k, l}) : test4 i j k l = true := by
  have hd : det3 (gr i) (gr j) (gr k) ≠ 0 := by
    intro hd
    obtain ⟨e, he⟩ := h.cr_ne (i := i) (j := j) (k := k) (by simp) (by simp) (by simp) hij hik hjk
    have he' : cr e (gr i) (gr j) ≠ 0 := by rw [← rho_cr]; exact fun h => he (rho_eq_zero.1 h)
    let u : Fin 18 → ℝ := fun m => if m = i then cr e (gr j) (gr k) else if m = j then
      cr e (gr k) (gr i) else if m = k then cr e (gr i) (gr j) else 0
    have ui : u i = cr e (gr j) (gr k) := by simp [u]
    have uj : u j = cr e (gr k) (gr i) := by simp [u, hij.symm]
    have uk : u k = cr e (gr i) (gr j) := by simp [u, hik.symm, hjk.symm]
    have u0 : ∀ m ∉ ({i, j, k} : Finset (Fin 18)), u m = 0 := fun m hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [u, hm]
    have hu : u = 0 := h.indep (l := l) (by simp) ((rel_three hij hik hjk u0).2 fun r => by
        rw [ui, uj, uk]
        have : cr e (gr j) (gr k) * gr i r + cr e (gr k) (gr i) * gr j r + cr e (gr i) (gr j) * gr k r
            = if r = e then det3 (gr i) (gr j) (gr k) else 0 := by
          fin_cases e <;> fin_cases r <;> simp [cr, det3] <;> ring
        rw [this, hd, ite_self])
      (fun m hm => u0 m fun h' => hm (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h' ⊢; tauto))
      (u0 l (by simp [hil.symm, hjl.symm, hkl.symm]))
    exact he' (by rw [← uk, hu]; rfl)
  obtain ⟨v, hr, hp, h0, -, -⟩ := h
  have hr := (rel_four hij hik hil hjk hjl hkl h0).1 hr
  have pi := hp i (by simp)
  have pj := hp j (by simp)
  have pk := hp k (by simp)
  have pl := hp l (by simp)
  have a0 := hr 0; have a1 := hr 1; have a2 := hr 2
  have hd' : -det3 (gr i) (gr j) (gr k) ≠ 0 := neg_ne_zero.2 hd
  have c1 : det3 (gr j) (gr k) (gr l) = v i * (-det3 (gr i) (gr j) (gr k) / v l) := by
    field_simp
    simp only [det3]
    linear_combination (gr j 1 * gr k 2 - gr j 2 * gr k 1) * a0
      - (gr j 0 * gr k 2 - gr j 2 * gr k 0) * a1 + (gr j 0 * gr k 1 - gr j 1 * gr k 0) * a2
  have c2 : -det3 (gr i) (gr k) (gr l) = v j * (-det3 (gr i) (gr j) (gr k) / v l) := by
    field_simp
    simp only [det3]
    linear_combination -(gr i 1 * gr k 2 - gr i 2 * gr k 1) * a0
      + (gr i 0 * gr k 2 - gr i 2 * gr k 0) * a1 - (gr i 0 * gr k 1 - gr i 1 * gr k 0) * a2
  have c3 : det3 (gr i) (gr j) (gr l) = v k * (-det3 (gr i) (gr j) (gr k) / v l) := by
    field_simp
    simp only [det3]
    linear_combination (gr i 1 * gr j 2 - gr i 2 * gr j 1) * a0
      - (gr i 0 * gr j 2 - gr i 2 * gr j 0) * a1 + (gr i 0 * gr j 1 - gr i 1 * gr j 0) * a2
  have c4 : -det3 (gr i) (gr j) (gr k) = v l * (-det3 (gr i) (gr j) (gr k) / v l) := by field_simp
  obtain ⟨s, hs, hsp⟩ := sign_of hd' pl
  have h1 : 0 < s * det3 (gr j) (gr k) (gr l) := by
    rw [c1, mul_left_comm]; exact mul_pos pi hsp
  have h2 : 0 < s * -det3 (gr i) (gr k) (gr l) := by
    rw [c2, mul_left_comm]; exact mul_pos pj hsp
  have h3 : 0 < s * det3 (gr i) (gr j) (gr l) := by
    rw [c3, mul_left_comm]; exact mul_pos pk hsp
  have h4 : 0 < s * -det3 (gr i) (gr j) (gr k) := by
    rw [c4, mul_left_comm]; exact mul_pos pl hsp
  simp only [test4, Bool.and_eq_true]
  exact ⟨same3_iff.2 ⟨s, hs, by simpa only [map_neg, rho_det3] using h1,
      by simpa only [map_neg, rho_det3] using h2, by simpa only [map_neg, rho_det3] using h3⟩,
    same3_iff.2 ⟨s, hs, by simpa only [map_neg, rho_det3] using h2,
      by simpa only [map_neg, rho_det3] using h3, by simpa only [map_neg, rho_det3] using h4⟩⟩

/-- The classification of the positive circuits. -/
theorem circ_iff (T : Finset (Fin 18)) : Circ T ↔
    (∃ i j, i < j ∧ T = {i, j} ∧ test2 i j = true) ∨
    (∃ i j k, (i < j ∧ j < k) ∧ T = {i, j, k} ∧ test3 i j k = true) ∨
    (∃ i j k l, (i < j ∧ j < k ∧ k < l) ∧ T = {i, j, k, l} ∧ test4 i j k l = true) := by
  constructor
  · intro h
    have h4 := h.card_le
    have h1 : 0 < T.card := by
      obtain ⟨v, -, -, -, hn, -⟩ := h
      exact Finset.card_pos.2 hn
    have : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 ∨ T.card = 4 := by omega
    rcases this with hc | hc | hc | hc
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
      obtain ⟨v, hr, hp, h0, -, -⟩ := h
      exfalso
      refine g0_ne i (funext fun r => rho_eq_zero.1 ?_)
      have := hr r
      rw [sum_supp (T := {i}) fun l hl => by rw [h0 l hl, zero_mul], Finset.sum_singleton] at this
      exact (mul_eq_zero.1 this).resolve_left (hp i (by simp)).ne'
    · obtain ⟨i, j, hij, rfl⟩ := sorted_two hc
      exact Or.inl ⟨i, j, hij, rfl, test2_of hij.ne h⟩
    · obtain ⟨i, j, k, ⟨hij, hjk⟩, rfl⟩ := sorted_three hc
      exact Or.inr (Or.inl ⟨i, j, k, ⟨hij, hjk⟩, rfl, test3_of hij.ne (hij.trans hjk).ne hjk.ne h⟩)
    · obtain ⟨i, j, k, l, ⟨hij, hjk, hkl⟩, rfl⟩ := sorted_four hc
      exact Or.inr (Or.inr ⟨i, j, k, l, ⟨hij, hjk, hkl⟩, rfl, test4_of hij.ne (hij.trans hjk).ne
        (hij.trans (hjk.trans hkl)).ne hjk.ne (hjk.trans hkl).ne hkl.ne h⟩)
  · rintro (⟨i, j, hij, rfl, h⟩ | ⟨i, j, k, ⟨hij, hjk⟩, rfl, h⟩ | ⟨i, j, k, l, ⟨hij, hjk, hkl⟩, rfl, h⟩)
    · exact circ_two hij.ne h
    · exact circ_three hij.ne (hij.trans hjk).ne hjk.ne h
    · exact circ_four hij.ne (hij.trans hjk).ne (hij.trans (hjk.trans hkl)).ne hjk.ne
        (hjk.trans hkl).ne hkl.ne h

/-- The supports of the 22 distinguished columns are positive circuits. -/
theorem circ_supp (c : Fin 22) : Circ (supp c) := by
  rw [circ_iff]
  revert c
  decide +kernel

end SlackRadical
