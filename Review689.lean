/-
The statement of erdos_689 is adapted from FormalConjectures/ErdosProblems/689.lean.
Copyright 2025 The Formal Conjectures Authors. Licensed under Apache-2.0.
https://www.apache.org/licenses/LICENSE-2.0

Review of Linmiao Xu's formal proof following Przemek Chojecki's reduction.
The proof of the eventual covering theorem is entirely upstream.
-/
import Solution

open Filter

namespace Review689

theorem erdos_689 :
    ∀ᶠ n in .atTop, ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 n,
      2 ≤ (Finset.Icc 1 n |>.filter fun p => p.Prime ∧ a p ≡ m [MOD p]).card := by
  exact Erdos689.Palomar.eventual_double_cover

/-- Two hits count distinct primes, even if the selected residues are numerically equal. -/
theorem pair_iff (n m : ℕ) (a : ℕ → ℕ) :
    2 ≤ ((Finset.Icc 1 n).filter fun p => p.Prime ∧ a p ≡ m [MOD p]).card ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ n ∧
        a p ≡ m [MOD p] ∧ a q ≡ m [MOD q] := by
  constructor
  · intro h
    obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp h
    obtain ⟨hp0, hpp, hpm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq0, hqp, hqm⟩ := Finset.mem_filter.mp hq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨p, q, hpp, hqp, hlt, (Finset.mem_Icc.mp hq0).2, hpm, hqm⟩
    · exact ⟨q, p, hqp, hpp, hgt, (Finset.mem_Icc.mp hp0).2, hqm, hpm⟩
  · rintro ⟨p, q, hp, hq, hpq, hqn, hpm, hqm⟩
    exact Finset.one_lt_card.mpr
      ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hpq.le.trans hqn⟩, hp, hpm⟩,
       q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.pos, hqn⟩, hq, hqm⟩, hpq.ne⟩

/-- One least nonnegative representative per prime, chosen before the target m. -/
theorem web_residues :
    ∀ᶠ n : ℕ in atTop, ∃ a : ℕ → ℕ,
      (∀ p : ℕ, p.Prime → p ≤ n → a p < p) ∧
      ∀ m ∈ Finset.Icc 1 n, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ n ∧
        m ≡ a p [MOD p] ∧ m ≡ a q [MOD q] := by
  refine erdos_689.mono ?_
  rintro n ⟨a, ha⟩
  refine ⟨fun p => a p % p, fun p hp _ => Nat.mod_lt _ hp.pos, ?_⟩
  intro m hm
  obtain ⟨p, q, hp, hq, hpq, hqn, hpm, hqm⟩ := (pair_iff n m a).mp (ha m hm)
  exact ⟨p, q, hp, hq, hpq, hqn, ((Nat.mod_modEq _ _).trans hpm).symm,
    ((Nat.mod_modEq _ _).trans hqm).symm⟩

def primes (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter Nat.Prime

def period (n : ℕ) : ℕ := ∏ p ∈ primes n, p

def Cover (n : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 n,
    2 ≤ ((Finset.Icc 1 n).filter fun p => p.Prime ∧ a p ≡ m [MOD p]).card

/-- Each of s+1 through s+n has two distinct prime factors no larger than n. -/
def Block (n s : ℕ) : Prop :=
  ∀ m ∈ Finset.Icc 1 n, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ n ∧ p * q ∣ s + m

def negResidue (x p : ℕ) : ℕ := (p - x % p) % p

theorem neg_spec (x p : ℕ) (hp : 0 < p) : x + negResidue x p ≡ 0 [MOD p] := by
  refine ((Nat.mod_modEq (p - x % p) p).add_left x).trans ?_
  refine ((Nat.mod_modEq x p).symm.add_right (p - x % p)).trans ?_
  rw [Nat.add_sub_of_le (Nat.mod_lt x hp).le]
  exact Nat.modulus_modEq_zero

theorem hit_iff {p s a m : ℕ} (hs : s + a ≡ 0 [MOD p]) :
    a ≡ m [MOD p] ↔ p ∣ s + m := by
  constructor
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp ((h.symm.add_left s).trans hs)
  · intro h
    exact Nat.ModEq.add_left_cancel' s (hs.trans (Nat.modEq_zero_iff_dvd.mpr h).symm)

/-- CRT reproduces every hit and every miss at the same offset for all targets. -/
theorem crt_hit_pattern (n : ℕ) (a : ℕ → ℕ) :
    ∃ s < period n, ∀ k p : ℕ, p.Prime → p ≤ n → ∀ m : ℕ,
      a p ≡ m [MOD p] ↔ p ∣ (s + period n * k) + m := by
  let b := fun p => negResidue (a p) p
  have hnz : ∀ p ∈ primes n, p ≠ 0 := fun _ h => (Finset.mem_filter.mp h).2.ne_zero
  have hcop : Set.Pairwise (↑(primes n) : Set ℕ) Nat.Coprime :=
    fun _ hp _ hq hne =>
      (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hne
  let x := Nat.chineseRemainderOfFinset b id (primes n) hnz hcop
  refine ⟨x.val, Nat.chineseRemainderOfFinset_lt_prod b id hnz hcop, ?_⟩
  intro k p hpp hpn m
  have hp : p ∈ primes n := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.pos, hpn⟩, hpp⟩
  have hx : x.val ≡ b p [MOD p] := x.property p hp
  have hd : p ∣ period n := Finset.dvd_prod_of_mem (fun i => i) hp
  have hs : x.val + period n * k ≡ x.val [MOD p] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hd k)
  apply hit_iff
  refine ((hs.trans hx).add_right (a p)).trans ?_
  rw [Nat.add_comm]
  exact neg_spec _ _ hpp.pos

/-- Exact at each length, including the empty interval. -/
theorem cover_iff_progression (n : ℕ) :
    Cover n ↔ ∃ s < period n, ∀ k : ℕ, Block n (s + period n * k) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨s, hs, hcrt⟩ := crt_hit_pattern n a
    refine ⟨s, hs, ?_⟩
    intro k m hm
    obtain ⟨p, q, hp, hq, hpq, hqn, hpm, hqm⟩ := (pair_iff n m a).mp (ha m hm)
    exact ⟨p, q, hp, hq, hpq, hqn,
      ((Nat.coprime_primes hp hq).mpr hpq.ne).mul_dvd_of_dvd_of_dvd
        ((hcrt k p hp (hpq.le.trans hqn) m).mp hpm) ((hcrt k q hq hqn m).mp hqm)⟩
  · rintro ⟨s, _, h⟩
    have hs : Block n s := by simpa only [Nat.mul_zero, Nat.add_zero] using h 0
    refine ⟨negResidue s, ?_⟩
    intro m hm
    obtain ⟨p, q, hp, hq, hpq, hqn, hd⟩ := hs m hm
    exact (pair_iff n m _).mpr ⟨p, q, hp, hq, hpq, hqn,
      (hit_iff (neg_spec s p hp.pos)).mpr (dvd_trans (dvd_mul_right p q) hd),
      (hit_iff (neg_spec s q hq.pos)).mpr (dvd_trans (dvd_mul_left q p) hd)⟩

/-- Every window of primorial length contains a start for such a block. -/
theorem repeated_blocks :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, ∃ s ∈ Finset.Ico B (B + period n), Block n s := by
  refine erdos_689.mono ?_
  intro n hn B
  obtain ⟨s, hs, h⟩ := (cover_iff_progression n).mp hn
  have hdiv := Nat.mod_add_div B (period n)
  have hmod := Nat.mod_lt B (Nat.zero_lt_of_lt hs)
  by_cases hle : B % period n ≤ s
  · refine ⟨_, Finset.mem_Ico.mpr ?_, h (B / period n)⟩
    omega
  · refine ⟨_, Finset.mem_Ico.mpr ?_, h (B / period n + 1)⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega

-- These controls test exact reuse of a proof term, not truth of either altered statement.
example : True := by
  have _original := erdos_689
  fail_if_success
    have _changed : ∀ᶠ n in .atTop, ∃ a : ℕ → ℕ, ∀ m ∈ Finset.Icc 1 n,
        3 ≤ (Finset.Icc 1 n |>.filter fun p => p.Prime ∧ a p ≡ m [MOD p]).card := erdos_689
  exact True.intro

example : True := by
  have _original := repeated_blocks
  fail_if_success
    have _changed : ∀ᶠ n : ℕ in atTop, ∀ B : ℕ,
        ∃ s ∈ Finset.Ico B (B + n), Block n s := repeated_blocks
  exact True.intro

end Review689

#print axioms Erdos689.Palomar.eventual_double_cover
#print axioms Erdos689.erdos_689_original_statement
#print axioms Erdos689.officialStatement_unconditional
#print axioms Erdos689.uniformLocalizedThreePrimeMajorArcLowerBound_unconditional
#print axioms Erdos689.actualMajorArcExactCanonicalCenterReindex_unconditional
#print axioms Review689.erdos_689
#print axioms Review689.pair_iff
#print axioms Review689.web_residues
#print axioms Review689.neg_spec
#print axioms Review689.hit_iff
#print axioms Review689.crt_hit_pattern
#print axioms Review689.cover_iff_progression
#print axioms Review689.repeated_blocks
