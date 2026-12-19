import Mathlib
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
namespace Xinghan.Center23460

def test (p : ℕ) : Bool := (List.range' 2 124).all (fun d => p % d != 0)

theorem test_spec {p : ℕ} (lo : 7820 ≤ p) (hi : p ≤ 15640) :
    test p = true ↔ Nat.Prime p := by
  simp only [test,List.all_eq_true,List.mem_range'_1,bne_iff_ne]
  constructor
  · intro h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega,?_⟩
    intro x hx hs hd
    have hh : Nat.sqrt p ≤ 125 := Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by omega : p < 126 * 126))
    exact h x (by omega) (Nat.mod_eq_zero_of_dvd hd)
  intro hp x hx
  intro h
  have := hp.eq_one_or_self_of_dvd x (Nat.dvd_of_mod_eq_zero h)
  omega

def tag (p : ℕ) := Nat.gcd (23460-p) 19019

def entries (l : List ℕ) : List ℕ :=
  ((l.filter (fun p => tag p != 1 && test p)).map tag)

def block (i k : ℕ) := entries (List.range' i k)


def active : List ℕ :=
  (((List.range' 7820 7821).filter (fun p => tag p != 1 && decide (Nat.Prime p))).map tag)

theorem active_as_test : active = block 7820 7821 := by
  apply congrArg (List.map tag)
  apply List.filter_congr
  intro p hp
  rw [List.mem_range'_1] at hp
  have he : test p = decide (Nat.Prime p) := by
    exact Bool.eq_iff_iff.mpr (by rw [test_spec (by omega) (by omega), decide_eq_true_eq])
  rw [he]

theorem add_block (i a b : ℕ) : block i (a+b) = block i a ++ block (i+a) b := by
  unfold block entries
  rw [← List.range'_append_1,List.filter_append,List.map_append]

def target : List ℕ :=
  List.replicate 101 7 ++ List.replicate 57 11 ++ List.replicate 43 13 ++
  List.replicate 32 19 ++ List.replicate 15 77 ++ List.replicate 13 91 ++
  List.replicate 7 133 ++ List.replicate 6 143 ++ List.replicate 2 209 ++
  List.replicate 3 247 ++ List.replicate 1 1463

theorem rows7820 : block 7820 400 = [19,77,143,7,19,13,7,7,7,91,19,11,7,7] := by decide +kernel

theorem rows8220 : block 8220 400 = [7,13,91,11,77,19,7,13,11,133,11,7,7,77] := by decide +kernel

theorem rows8620 : block 8620 400 = [91,7,7,143,77,13,11,7,19,13,11,247,7,11,11,133,19] := by decide +kernel

theorem rows9020 : block 9020 400 = [13,7,11,91,7,13,7,13,11,7,19,11,7,11,19] := by decide +kernel

theorem rows9420 : block 9420 400 = [13,7,7,11,13,19,7,7,77,91,11,7,11,11,7,7] := by decide +kernel

theorem rows9820 : block 9820 400 = [7,7,91,7,11,11,7,19,7,77,19,7] := by decide +kernel

theorem rows10220 : block 10220 400 = [7,11,7,19,11,13,247,7,7,13,11,7,133,19,77] := by decide +kernel

theorem rows10620 : block 10620 400 = [7,11,209,143,11,13,7,7,13,77,7,19,7,91] := by decide +kernel

theorem rows11020 : block 11020 400 = [13,7,13,7,11,11,19,11,7,13,7,7,13,11,7] := by decide +kernel

theorem rows11420 : block 11420 400 = [11,19,7,7,11,13,11,19,11,7,11,19] := by decide +kernel

theorem rows11820 : block 11820 400 = [77,91,19,7,13,77,13,19,7,7,11,7,11,143,7,7] := by decide +kernel

theorem rows12220 : block 12220 400 = [7,13,11,7,19,7,7,7,133,7,19,13,7,13,7,19] := by decide +kernel

theorem rows12620 : block 12620 400 = [11,7,11,7,77,19,7,11,7,11,77,13,133,7,7] := by decide +kernel

theorem rows13020 : block 13020 400 = [7,11,7,13,11,7,13,7,91,1463,13,11,7,13,11] := by decide +kernel

theorem rows13420 : block 13420 400 = [7,13,7,7,19,13,7,13,77,13,7,91,133,19,7] := by decide +kernel

theorem rows13820 : block 13820 400 = [7,143,11,19,13,7,11,13,11,11,91,77,19] := by decide +kernel

theorem rows14220 : block 14220 400 = [13,247,11,13,11,7,7,7,13,133,11,7,7] := by decide +kernel

theorem rows14620 : block 14620 400 = [11,91,7,7,143,77,7,13,11,209,19,11,7,7] := by decide +kernel

theorem rows15020 : block 15020 400 = [7,13,7,7,11,19,7,19,7,11,7,11,91,13] := by decide +kernel

theorem rows15420 : block 15420 221 = [13,19,7,11,13] := by decide +kernel

theorem by_cover (l r q : List ℕ)
    (h : ∀ x ∈ l ++ r, x ∈ q)
    (c : ∀ x ∈ q, l.count x = r.count x) : l.Perm r := by
  rw [List.perm_iff_count]
  intro x
  by_cases a : x ∈ q
  · exact c x a
  have hh : x ∉ l ++ r := fun b => a (h x b)
  rw [List.mem_append,not_or] at hh
  rw [List.count_eq_zero_of_not_mem hh.1, List.count_eq_zero_of_not_mem hh.2]

theorem tally : active.Perm target := by
  rw [active_as_test]
  rw [show block 7820 7821 = block 7820 400 ++ block 8220 7421 from add_block 7820 400 7421, rows7820]
  rw [show block 8220 7421 = block 8220 400 ++ block 8620 7021 from add_block 8220 400 7021, rows8220]
  rw [show block 8620 7021 = block 8620 400 ++ block 9020 6621 from add_block 8620 400 6621, rows8620]
  rw [show block 9020 6621 = block 9020 400 ++ block 9420 6221 from add_block 9020 400 6221, rows9020]
  rw [show block 9420 6221 = block 9420 400 ++ block 9820 5821 from add_block 9420 400 5821, rows9420]
  rw [show block 9820 5821 = block 9820 400 ++ block 10220 5421 from add_block 9820 400 5421, rows9820]
  rw [show block 10220 5421 = block 10220 400 ++ block 10620 5021 from add_block 10220 400 5021, rows10220]
  rw [show block 10620 5021 = block 10620 400 ++ block 11020 4621 from add_block 10620 400 4621, rows10620]
  rw [show block 11020 4621 = block 11020 400 ++ block 11420 4221 from add_block 11020 400 4221, rows11020]
  rw [show block 11420 4221 = block 11420 400 ++ block 11820 3821 from add_block 11420 400 3821, rows11420]
  rw [show block 11820 3821 = block 11820 400 ++ block 12220 3421 from add_block 11820 400 3421, rows11820]
  rw [show block 12220 3421 = block 12220 400 ++ block 12620 3021 from add_block 12220 400 3021, rows12220]
  rw [show block 12620 3021 = block 12620 400 ++ block 13020 2621 from add_block 12620 400 2621, rows12620]
  rw [show block 13020 2621 = block 13020 400 ++ block 13420 2221 from add_block 13020 400 2221, rows13020]
  rw [show block 13420 2221 = block 13420 400 ++ block 13820 1821 from add_block 13420 400 1821, rows13420]
  rw [show block 13820 1821 = block 13820 400 ++ block 14220 1421 from add_block 13820 400 1421, rows13820]
  rw [show block 14220 1421 = block 14220 400 ++ block 14620 1021 from add_block 14220 400 1021, rows14220]
  rw [show block 14620 1021 = block 14620 400 ++ block 15020 621 from add_block 14620 400 621, rows14620]
  rw [show block 15020 621 = block 15020 400 ++ block 15420 221 from add_block 15020 400 221, rows15020]
  rw [rows15420]
  apply by_cover _ _ [7,11,13,19,77,91,133,143,209,247,1463]
  · decide +kernel
  · decide +kernel

end Xinghan.Center23460
