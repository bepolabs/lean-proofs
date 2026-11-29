import OMAStatements.S_oeis_a245690
import Mathlib

/-! Disproof. Write `q = lpnd n` (all primes below `q` divide `n`) and `d = sdiv n`.
* For every prime `7 ≤ q < 239` some squarefree product `c` of primes below `q` lies in
  `(q, q + 6)`, so `q < d ≤ c < q + 6` and `a n = d - q < 6`.
* For `q > 239` the number `n` is a multiple of `239 * 233#`.
* For `q = 239`, `n = 233# * k`; if `k ≤ 6` then `244 ∣ n` (k even) or `246 ∣ n` and `49 ∤ n` (k odd),
  so `a n ≠ 6`.
Hence the least `n ≥ 3` with `a n = 6` is `7 * 233#` (there `lpnd = 239` and `sdiv = 245 = 5 * 7^2`),
which is not a primorial since it is divisible by `49`. -/

namespace OMA.D245690

open OMA.S_oeis_a245690

/-- `233#`, the product of the primes below `239`. -/
def L : ℕ := 4445236185272185438169240794291312557432222642727183809026451438704160103479600800432029464270

lemma L_eq : L = ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233} : Finset ℕ), p := by
  simp [L]

lemma L_dvd {n : ℕ} (h : ∀ p, p.Prime → p < 239 → p ∣ n) : L ∣ n := by
  rw [L_eq]
  apply Finset.prod_primes_dvd
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.prime_iff.mp (by norm_num)
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h _ (by norm_num) (by norm_num)

lemma primes_dvd_L (p : ℕ) (hp : p.Prime) (hlt : p < 239) : p ∣ L := by
  interval_cases p <;> first | (exfalso; norm_num at hp; done) | norm_num [L]

lemma lpnd_spec {n : ℕ} (hn : 0 < n) :
    (lpnd n).Prime ∧ ¬ lpnd n ∣ n ∧ ∀ p, p.Prime → p < lpnd n → p ∣ n := by
  have hne : {p : ℕ | p.Prime ∧ ¬ p ∣ n}.Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (n + 1)
    exact ⟨p, hp2, fun h => by have := Nat.le_of_dvd hn h; omega⟩
  have hmem := Nat.sInf_mem hne
  refine ⟨hmem.1, hmem.2, fun p hp hlt => ?_⟩
  by_contra hnd
  exact Nat.notMem_of_lt_sInf hlt ⟨hp, hnd⟩

lemma sdiv_spec {n c : ℕ} (hc : lpnd n < c) (hcn : c ∣ n) :
    lpnd n < sdiv n ∧ sdiv n ≤ c ∧ sdiv n ∣ n := by
  have hne : {d : ℕ | lpnd n < d ∧ d ∣ n}.Nonempty := ⟨c, hc, hcn⟩
  have hmem := Nat.sInf_mem hne
  exact ⟨hmem.1, Nat.sInf_le ⟨hc, hcn⟩, hmem.2⟩

lemma a_lt_of {n c : ℕ} (h6 : 6 ≤ lpnd n) (hc : lpnd n < c) (hc6 : c < lpnd n + 6)
    (hcn : c ∣ n) : a n < 6 := by
  obtain ⟨h1, h2, -⟩ := sdiv_spec hc hcn
  unfold a
  have e : sdiv n = (sdiv n - lpnd n) + lpnd n := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

lemma tab (q : ℕ) (hq : q.Prime) (h7 : 7 ≤ q) (h239 : q < 239) :
    ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p < q) ∧ q < ∏ p ∈ s, p ∧ ∏ p ∈ s, p < q + 6 := by
  interval_cases q
  · exact ⟨{2, 5}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 7}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · exact ⟨{2, 7}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{3, 7}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · exact ⟨{3, 7}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 13}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 3, 5}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · exact ⟨{3, 11}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 19}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 3, 7}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · exact ⟨{2, 23}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{3, 17}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{5, 11}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 31}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · exact ⟨{2, 31}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{3, 23}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 37}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · exact ⟨{2, 37}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 41}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{5, 17}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{7, 13}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 3, 17}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 3, 17}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · exact ⟨{3, 5, 7}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 5, 11}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · exact ⟨{2, 5, 11}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 3, 19}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{3, 43}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{7, 19}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 3, 23}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · exact ⟨{3, 47}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 7, 11}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · exact ⟨{2, 7, 11}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 79}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{3, 5, 11}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 5, 17}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 3, 29}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 7, 13}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · exact ⟨{2, 7, 13}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 97}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · exact ⟨{2, 97}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{3, 67}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · exact ⟨{3, 67}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{3, 71}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 113}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{2, 5, 23}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · exact ⟨{2, 5, 23}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · exact ⟨{5, 47}, by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num, by decide, by decide⟩
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq
  · norm_num at hq

lemma not_primorial (m : ℕ) : 7 * L ≠ primorial m := by
  intro hm
  have h49 : 7 * 7 ∣ primorial m := hm ▸ (by norm_num [L] : 7 * 7 ∣ 7 * L)
  unfold primorial at h49
  set s := (Finset.range (m + 1)).filter Nat.Prime with hsdef
  have h7 : (7 : ℕ).Prime := by norm_num
  by_cases hs : 7 ∈ s
  · rw [← Finset.mul_prod_erase s (fun p => p) hs] at h49
    have h7' : 7 ∣ ∏ p ∈ s.erase 7, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h49
    obtain ⟨p, hp, h7p⟩ := (Prime.dvd_finsetProd_iff h7.prime _).mp h7'
    have hpprime : p.Prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
    have := (Nat.prime_dvd_prime_iff_eq h7 hpprime).mp h7p
    exact (Finset.ne_of_mem_erase hp) this.symm
  · have h7' : 7 ∣ ∏ p ∈ s, p := dvd_trans (by norm_num) h49
    obtain ⟨p, hp, h7p⟩ := (Prime.dvd_finsetProd_iff h7.prime _).mp h7'
    have hpprime := (Finset.mem_filter.mp hp).2
    have := (Nat.prime_dvd_prime_iff_eq h7 hpprime).mp h7p
    exact hs (this ▸ hp)

lemma lpnd_f : lpnd (7 * L) = 239 := by
  obtain ⟨hqp, hqn, -⟩ := lpnd_spec (n := 7 * L) (by norm_num [L])
  have hle : lpnd (7 * L) ≤ 239 := Nat.sInf_le ⟨by norm_num, by norm_num [L]⟩
  by_contra hne
  exact hqn (dvd_mul_of_dvd_right (primes_dvd_L _ hqp (by omega)) 7)

lemma mem_f : 3 ≤ 7 * L ∧ a (7 * L) = 6 := by
  refine ⟨by norm_num [L], ?_⟩
  obtain ⟨h1, h2, h3⟩ := sdiv_spec (n := 7 * L) (c := 245) (by rw [lpnd_f]; norm_num)
    (by norm_num [L])
  rw [lpnd_f] at h1
  unfold a
  rw [lpnd_f]
  generalize sdiv (7 * L) = d at h1 h2 h3 ⊢
  interval_cases d <;> first | (norm_num [L] at h3; done) | norm_num

lemma least_f (n : ℕ) (hn3 : 3 ≤ n) (ha : a n = 6) : 7 * L ≤ n := by
  by_contra hlt
  push Not at hlt
  have hLpos : 0 < L := by norm_num [L]
  obtain ⟨hqp, hqn, hbelow⟩ := lpnd_spec (by omega : 0 < n)
  have hq6 : 6 < lpnd n := by
    have : a n < lpnd n := Nat.mod_lt _ hqp.pos
    omega
  rcases lt_trichotomy (lpnd n) 239 with hq | hq | hq
  · obtain ⟨s, hs, h1, h2⟩ := tab (lpnd n) hqp (by omega) hq
    have hc : ∏ p ∈ s, p ∣ n := Finset.prod_primes_dvd _ (fun x hx => (hs x hx).1.prime)
      (fun x hx => hbelow x (hs x hx).1 (hs x hx).2)
    have := a_lt_of (by omega) h1 h2 hc
    omega
  · have hL : L ∣ n := L_dvd (fun p hp hlt => hbelow p hp (by omega))
    obtain ⟨k, rfl⟩ := hL
    have hk : k < 7 := by
      by_contra hk7
      push Not at hk7
      have : L * 7 ≤ L * k := Nat.mul_le_mul_left L hk7
      omega
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; omega
      · exact h0
    have h6 : 6 ≤ lpnd (L * k) := by omega
    interval_cases k
    · obtain ⟨h1, h2, h3⟩ := sdiv_spec (n := L * 1) (c := 246) (by omega) (by norm_num [L])
      unfold a at ha; rw [hq] at h1 ha
      generalize sdiv (L * 1) = d at h1 h2 h3 ha
      interval_cases d <;> first | (norm_num [L] at h3; done) | (norm_num at ha; done)
    · have := a_lt_of (c := 244) h6 (by omega) (by omega) (by norm_num [L]); omega
    · obtain ⟨h1, h2, h3⟩ := sdiv_spec (n := L * 3) (c := 246) (by omega) (by norm_num [L])
      unfold a at ha; rw [hq] at h1 ha
      generalize sdiv (L * 3) = d at h1 h2 h3 ha
      interval_cases d <;> first | (norm_num [L] at h3; done) | (norm_num at ha; done)
    · have := a_lt_of (c := 244) h6 (by omega) (by omega) (by norm_num [L]); omega
    · obtain ⟨h1, h2, h3⟩ := sdiv_spec (n := L * 5) (c := 246) (by omega) (by norm_num [L])
      unfold a at ha; rw [hq] at h1 ha
      generalize sdiv (L * 5) = d at h1 h2 h3 ha
      interval_cases d <;> first | (norm_num [L] at h3; done) | (norm_num at ha; done)
    · have := a_lt_of (c := 244) h6 (by omega) (by omega) (by norm_num [L]); omega
  · have hL : L ∣ n := L_dvd (fun p hp hlt => hbelow p hp (by omega))
    have h239 : 239 ∣ n := hbelow 239 (by norm_num) hq
    have hcop : Nat.Coprime 239 L := by norm_num [L]
    have := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h239 hL)
    omega

end OMA.D245690

open OMA.D245690 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a245690.main) := by
  intro h
  obtain ⟨⟨m, hm⟩, -⟩ := h 6 (by norm_num) (7 * L) ⟨mem_f, fun n hn => least_f n hn.1 hn.2⟩
  exact not_primorial m hm
