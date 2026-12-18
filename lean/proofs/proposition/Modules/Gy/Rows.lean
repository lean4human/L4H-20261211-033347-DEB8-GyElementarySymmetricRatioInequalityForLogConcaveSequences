import Mathlib

namespace Gy

noncomputable def gap (z : ℕ → ℝ) (j : ℕ) := z (j+1) - z j

noncomputable def denom (r : ℝ) (z : ℕ → ℝ) (j : ℕ) := 1 + r * z j - z (j-1)

structure Step (n : ℕ) (r : ℝ) (z w : ℕ → ℝ) : Prop where
  hr : 0 < r
  h0 : z 0 = 0
  hn : z n = 1
  hinc : ∀ j, j < n → z j < z (j+1)
  hw0 : w 0 = 0
  hwn : w (n+1) = 1
  recurrence : ∀ j, 1 ≤ j → j ≤ n → w j = r * z j / denom r z j

namespace Step

variable {n : ℕ} {r : ℝ} {z w : ℕ → ℝ} (h : Step n r z w)

include h

theorem mono {i j : ℕ} (hij : i < j) (hj : j ≤ n) : z i < z j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · subst i
      exact h.hinc j hj
    exact (ih (by omega) (by omega)).trans (h.hinc j hj)

theorem pos {j : ℕ} (ha : 1 ≤ j) (hb : j ≤ n) : 0 < z j := by
  rw [← h.h0]
  exact h.mono ha hb

theorem prev {j : ℕ} (ha : 1 ≤ j) (hb : j ≤ n) : z (j-1) < 1 := by
  rw [← h.hn]
  exact h.mono (by omega) le_rfl

theorem den_pos {j : ℕ} (ha : 1 ≤ j) (hb : j ≤ n) : 0 < denom r z j := by
  unfold denom
  linarith only [mul_pos h.hr (h.pos ha hb), h.prev ha hb]

private lemma eqn {j : ℕ} (ha : 1 ≤ j) (hb : j ≤ n) :
    w j * denom r z j = r * z j :=
  (eq_div_iff (h.den_pos ha hb).ne').mp (h.recurrence j ha hb)

theorem w_le {j : ℕ} (hj : j ≤ n+1) : w j ≤ 1 := by
  by_cases hzero : j = 0
  · rw [hzero, h.hw0]
    exact zero_le_one
  by_cases htop : j = n+1
  · rw [htop, h.hwn]
  have ha : 1 ≤ j := by omega
  have hb : j ≤ n := by omega
  rw [h.recurrence j ha hb]
  apply (div_le_iff₀ (h.den_pos ha hb)).mpr
  unfold denom
  linarith only [h.prev ha hb]

theorem w_nonneg {j : ℕ} (hj : j ≤ n+1) : 0 ≤ w j := by
  by_cases hzero : j = 0
  · rw [hzero, h.hw0]
  by_cases htop : j = n+1
  · rw [htop, h.hwn]
    exact zero_le_one
  have ha : 1 ≤ j := by omega
  have hb : j ≤ n := by omega
  rw [h.recurrence j ha hb]
  exact (div_pos (mul_pos h.hr (h.pos ha hb)) (h.den_pos ha hb)).le

theorem inc : ∀ j, j < n+1 → w j < w (j+1) := by
  intro j hj
  by_cases he : j = n
  · rw [he, h.hwn]
    have hn : 1 ≤ n := by
      by_contra! e
      have h0 := h.h0
      rw [show 0 = n by omega, h.hn] at h0
      norm_num at h0
    rw [h.recurrence n hn le_rfl]
    apply (div_lt_iff₀ (h.den_pos hn le_rfl)).mpr
    unfold denom
    linarith only [h.prev hn le_rfl]
  have hb : j+1 ≤ n := by omega
  rw [h.recurrence (j+1) (by omega) hb]
  by_cases hzero : j = 0
  · rw [hzero, h.hw0]
    exact div_pos (mul_pos h.hr (h.pos (by omega) (by omega))) (h.den_pos (by omega) (by omega))
  have ha : 1 ≤ j := by omega
  rw [h.recurrence j ha (by omega)]
  apply (div_lt_div_iff₀ (h.den_pos ha (by omega)) (h.den_pos (by omega) hb)).mpr
  have hz := h.hinc j hb
  have hz' : z (j-1) < z j := h.mono (by omega) (by omega)
  have h₁ := mul_pos (mul_pos h.hr (sub_pos.mpr hz)) (sub_pos.mpr (h.prev ha (by omega)))
  have h₂ := mul_pos (mul_pos h.hr (h.pos ha (by omega))) (sub_pos.mpr hz')
  simp only [denom, Nat.add_sub_cancel]
  linarith only [h₁, h₂]

private lemma gap_identity (j : ℕ) (ha : 1 ≤ j) (hb : j ≤ n) :
    denom r z j * (r * gap w j - gap w (j-1)) =
      r * (1 - w (j+1)) * (r * gap z j - gap z (j-1)) +
        w (j-1) * (r * gap z (j-1) - gap z (j-2)) := by
  have e := h.eqn ha hb
  have en : w (j+1) * denom r z (j+1) = r * z (j+1) := by
    by_cases hj : j = n
    · subst j
      simp [h.hwn, denom, h.hn]
    exact h.eqn (by omega) (by omega)
  have ep : w (j-1) * denom r z (j-1) = r * z (j-1) := by
    by_cases hj : j = 1
    · simp [hj, h.hw0, h.h0]
    exact h.eqn (by omega) (by omega)
  simp only [denom, Nat.add_sub_cancel, Nat.sub_sub] at en e ep
  by_cases hj : j = 1
  · subst j
    simp only [denom, gap, Nat.reduceSub, h.hw0, h.h0] at en e ⊢
    linear_combination r * en - (r+1) * e
  simp only [denom, gap, Nat.sub_add_cancel ha, show j-2+1 = j-1 by omega]
  linear_combination r * en - (r+1) * e + ep

theorem gap_le (hg : ∀ j, 1 ≤ j → j < n → gap z (j-1) ≤ r * gap z j) :
    ∀ j, 1 ≤ j → j < n+1 → gap w (j-1) ≤ r * gap w j := by
  intro j ha hb
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (h.den_pos ha (by omega))
  rw [h.gap_identity j ha (by omega)]
  apply add_nonneg
  · by_cases he : j = n
    · rw [he, h.hwn, sub_self, mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg h.hr.le (sub_nonneg.mpr (h.w_le hb)))
      (sub_nonneg.mpr (hg j ha (by omega)))
  · by_cases he : j = 1
    · simp [he, h.hw0]
    exact mul_nonneg (h.w_nonneg (by omega)) (sub_nonneg.mpr (hg (j-1) (by omega) (by omega)))

theorem gap_ge (hg : ∀ j, 1 ≤ j → j < n → r * gap z j ≤ gap z (j-1)) :
    ∀ j, 1 ≤ j → j < n+1 → r * gap w j ≤ gap w (j-1) := by
  intro j ha hb
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ (h.den_pos ha (by omega))
  rw [h.gap_identity j ha (by omega)]
  apply add_nonpos
  · by_cases he : j = n
    · rw [he, h.hwn, sub_self, mul_zero, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h.hr.le (sub_nonneg.mpr (h.w_le hb)))
      (sub_nonpos.mpr (hg j ha (by omega)))
  · by_cases he : j = 1
    · simp [he, h.hw0]
    exact mul_nonpos_of_nonneg_of_nonpos (h.w_nonneg (by omega))
      (sub_nonpos.mpr (hg (j-1) (by omega) (by omega)))

private lemma ratio_eq {j : ℕ} (ha : 1 ≤ j) (hb : j ≤ n) :
    w j / z j = r / denom r z j := by
  rw [h.recurrence j ha hb]
  have hz := (h.pos ha hb).ne'
  have hd := (h.den_pos ha hb).ne'
  field_simp

theorem ratio_le (hg : ∀ j, 1 ≤ j → j < n → gap z (j-1) ≤ r * gap z j) :
    ∀ j, 1 ≤ j → j < n → w (j+1) / z (j+1) ≤ w j / z j := by
  intro j ha hb
  rw [h.ratio_eq ha (by omega), h.ratio_eq (by omega) hb]
  apply div_le_div_of_nonneg_left h.hr.le (h.den_pos ha (by omega))
  have hgap := hg j ha hb
  simp only [denom, gap, Nat.sub_add_cancel ha, Nat.succ_eq_add_one, Nat.add_sub_cancel] at hgap ⊢
  linarith

theorem ratio_ge (hg : ∀ j, 1 ≤ j → j < n → r * gap z j ≤ gap z (j-1)) :
    ∀ j, 1 ≤ j → j < n → w j / z j ≤ w (j+1) / z (j+1) := by
  intro j ha hb
  rw [h.ratio_eq ha (by omega), h.ratio_eq (by omega) hb]
  apply div_le_div_of_nonneg_left h.hr.le (h.den_pos (by omega) hb)
  have hgap := hg j ha hb
  simp only [denom, gap, Nat.sub_add_cancel ha, Nat.succ_eq_add_one, Nat.add_sub_cancel] at hgap ⊢
  linarith

end Step



noncomputable def E (x : ℕ → ℝ) (m d : ℕ) : ℝ :=
  ∑ I ∈ (Finset.range m).powersetCard d, ∏ i ∈ I, x (i+1)

noncomputable def z (x : ℕ → ℝ) (n j : ℕ) : ℝ :=
  E x (n-1) (n-j) / E x n (n-j)

theorem Epos (x : ℕ → ℝ) (hx : ∀ i, 1 ≤ i → 0 < x i)
    (m d : ℕ) (h : d ≤ m) : 0 < E x m d := by
  unfold E
  apply Finset.sum_pos
  · intro I _
    exact Finset.prod_pos (fun i _ => hx _ (by omega))
  · exact Finset.powersetCard_nonempty.mpr (by simpa using h)

theorem Erec (x : ℕ → ℝ) (m d : ℕ) :
    E x (m+1) (d+1) = E x m (d+1) + x (m+1) * E x m d := by
  have hf : ∀ I ∈ (Finset.range m).powersetCard d, m ∉ I := by
    intro I hI h
    exact Finset.notMem_range_self ((Finset.mem_powersetCard.mp hI).1 h)
  have hd : Disjoint ((Finset.range m).powersetCard (d+1))
      (((Finset.range m).powersetCard d).image (insert m)) := by
    rw [Finset.disjoint_left]
    intro I hI hJ
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hJ
    exact Finset.notMem_range_self ((Finset.mem_powersetCard.mp hI).1 (Finset.mem_insert_self _ _))
  unfold E
  rw [Finset.range_add_one, Finset.powersetCard_succ_insert Finset.notMem_range_self,
    Finset.sum_union hd, Finset.sum_image, Finset.mul_sum]
  · exact congrArg (_ + ·) (Finset.sum_congr rfl fun I hI => Finset.prod_insert (hf I hI))
  · intro I hI J hJ he
    have h := congrArg (fun s : Finset ℕ => s.erase m) he
    simpa [Finset.erase_insert (hf I hI), Finset.erase_insert (hf J hJ)] using h

theorem z0 (x : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) : z x n 0 = 0 := by
  have he : (Finset.range (n-1)).powersetCard n = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_range]; omega)
  simp [z, E, he]

theorem ztop (x : ℕ → ℝ) (n : ℕ) : z x n n = 1 := by
  simp [z, E]

private lemma ratio_formula (x : ℕ → ℝ) (hx : ∀ i, 1 ≤ i → 0 < x i)
    (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (ha : 1 ≤ j) (hb : j ≤ n) :
    z x (n+1) j = x n / x (n+1) * z x n j / denom (x n / x (n+1)) (z x n) j := by
  let d := n-j
  have ha' := Epos x hx (n-1) d (by unfold d; omega)
  have hb' := Epos x hx n d (by unfold d; omega)
  have hc := Epos x hx n (d+1) (by unfold d; omega)
  have hd := Epos x hx (n+1) (d+1) (by unfold d; omega)
  have he := Erec x (n-1) d
  rw [Nat.sub_add_cancel hn] at he
  have hf := Erec x n d
  have hn' := hx n hn
  have hn'' := hx (n+1) (by omega)
  unfold denom z
  rw [show n+1-j=d+1 by unfold d; omega, show n-(j-1)=d+1 by unfold d; omega,
    Nat.add_sub_cancel]
  have hg : 1 + x n / x (n+1) * (E x (n-1) d / E x n d) -
      E x (n-1) (d+1) / E x n (d+1) =
      x n / x (n+1) * (E x (n-1) d / E x n d) * (E x (n+1) (d+1) / E x n (d+1)) := by
    field_simp
    rw [hf, he]
    ring
  rw [hg, show n-j = d by rfl]
  field_simp

theorem step (x : ℕ → ℝ) (hx : ∀ i, 1 ≤ i → 0 < x i) (n : ℕ) (hn : 1 ≤ n) :
    Step n (x n / x (n+1)) (z x n) (z x (n+1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨div_pos (hx _ le_rfl) (hx _ (by decide)), z0 x _ le_rfl, ztop x _, ?_,
      z0 x _ (by decide), ztop x _, ratio_formula x hx _ le_rfl⟩
    intro j hj
    rw [show j = 0 by omega, z0 x _ le_rfl, ztop x 1]
    exact zero_lt_one
  | succ n hn ih =>
    exact ⟨div_pos (hx _ (by omega)) (hx _ (by omega)), z0 x _ (by omega),
      ztop x _, ih.inc, z0 x _ (by omega), ztop x _, ratio_formula x hx _ (by omega)⟩

end Gy
