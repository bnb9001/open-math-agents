import OMAStatements.S_oeis_a069883

/-!
Refutation: a nontrivial `n`-th power `m = k ^ n > 1` has `k ≥ 2`, so `m ≥ 2 ^ n`, which exceeds
any fixed bound `C` once `n = C + 2`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a069883.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨m, ⟨h1, -, k, rfl⟩, hle⟩ := hC (C + 2) (by omega)
  have hk : 2 ≤ k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> simp at h1
    · exact h
  have h2 : 2 ^ (C + 2) ≤ k ^ (C + 2) := Nat.pow_le_pow_left hk _
  have h3 : C + 2 < 2 ^ (C + 2) := Nat.lt_two_pow_self
  omega
