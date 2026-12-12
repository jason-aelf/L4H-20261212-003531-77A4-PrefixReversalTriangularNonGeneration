import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n m k : ℕ) (hk : 2 ≤ k) (hkm : k < m) (hmn : m < n),
    let reverseIndex (len : ℕ) (hlen : len ≤ n) (i : Fin n) : Fin n :=
      if hi : i.val < len then ⟨len - 1 - i.val, by omega⟩ else i
    let prefixReversal (len : ℕ) (hlen : len ≤ n) : Equiv.Perm (Fin n) :=
      have involutive : Function.Involutive (reverseIndex len hlen) := by
        intro i
        by_cases hi : i.val < len
        · have hj : len - 1 - i.val < len := by omega
          apply Fin.ext
          simp only [reverseIndex, dif_pos hi, dif_pos hj]
          omega
        · simp only [reverseIndex, dif_neg hi]
      involutive.toPerm (reverseIndex len hlen)
    let generated := Subgroup.closure
      ({prefixReversal n le_rfl, prefixReversal m (Nat.le_of_lt hmn),
        prefixReversal k (Nat.le_of_lt (hkm.trans hmn))} : Set (Equiv.Perm (Fin n)))
    (m + k < n → generated ≠ ⊤) ∧
      (Odd n → m + k < n - 1 → generated ≠ ⊤)
