import OMAStatements.S_oeis_a395896
import Mathlib

open OMA.S_oeis_a395896 UniqueFactorizationMonoid in
theorem OMA.solution : type_of% @OMA.S_oeis_a395896.main := fun n ⟨j, hj⟩ => by
  have ho : Odd (squarefreeTerm n) := by
    rw [squarefreeTerm, hj, ← two_mul, Nat.bitIndices_two_mul]
    refine Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun i hi => ?_
    simp only [List.mem_toFinset, List.mem_map] at hi
    obtain ⟨t, -, rfl⟩ := hi
    exact (Nat.prime_nth_prime _).odd_of_ne_two (by have := Nat.add_two_le_nth_prime (t + 1); omega)
  rw [a, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro k hk ⟨h1, h2⟩
  have H x (h : radical x ∣ squarefreeTerm n) (e : Even x) (_ : x ≠ 0) : False := by
    obtain ⟨e', he⟩ := (exists_dvd_pow_iff_radical_dvd ‹_›).2 h
    exact ho.pow.not_two_dvd_nat (e.two_dvd.trans he)
  rcases Nat.even_or_odd k with h | h
  exacts [H k h1 h (by simp at hk; omega), H _ h2 h.add_one (by omega)]
