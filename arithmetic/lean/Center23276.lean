import Mathlib
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
namespace Xinghan.Center23276

def test (p : ℕ) : Bool := (List.range' 2 124).all (fun d => p % d != 0)

theorem test_spec {p : ℕ} (lo : 7759 ≤ p) (hi : p ≤ 15517) :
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

def tag (p : ℕ) := Nat.gcd (23276-p) 440895

def extra : List ℕ := [7951,8191,9421,10831,11971]
def keep (p : ℕ) : Bool :=
  (tag p != 1 && tag p % 3 != 0 && tag p % 5 != 0) || decide (p ∈ extra)

def entries (l : List ℕ) : List ℕ :=
  ((l.filter (fun p => keep p && test p)).map tag)

def block (i k : ℕ) := entries (List.range' i k)


def active : List ℕ :=
  (((List.range' 7759 7759).filter (fun p => keep p && decide (Nat.Prime p))).map tag)

theorem active_as_test : active = block 7759 7759 := by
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
  List.replicate 38 7 ++
  List.replicate 21 13 ++
  List.replicate 15 17 ++
  List.replicate 12 19 ++
  List.replicate 5 91 ++
  List.replicate 4 119 ++
  List.replicate 2 133 ++
  List.replicate 1 221 ++
  List.replicate 1 247 ++
  List.replicate 1 1729 ++
  List.replicate 1 5 ++
  List.replicate 1 35 ++
  List.replicate 1 85 ++
  List.replicate 1 95 ++
  List.replicate 1 11305

theorem rows7759 : block 7759 400 = [17,19,5,17,13] := by decide +kernel

theorem rows8159 : block 8159 400 = [35,247,7,13,7,91,7] := by decide +kernel

theorem rows8559 : block 8559 400 = [13,13,17,7,133,7,19] := by decide +kernel

theorem rows8959 : block 8959 400 = [19,17,13,7,7,7,17,19] := by decide +kernel

theorem rows9359 : block 9359 400 = [85,19,13,7] := by decide +kernel

theorem rows9759 : block 9759 400 = [13,7,119,7] := by decide +kernel

theorem rows10159 : block 10159 400 = [13,7,7] := by decide +kernel

theorem rows10559 : block 10559 400 = [91,7,95,7,13] := by decide +kernel

theorem rows10959 : block 10959 400 = [7,19,1729,119,19,7,13] := by decide +kernel

theorem rows11359 : block 11359 400 = [7,7,7,7,91,19] := by decide +kernel

theorem rows11759 : block 11759 400 = [7,13,11305,17,7,13] := by decide +kernel

theorem rows12159 : block 12159 400 = [17,13,17,7,7] := by decide +kernel

theorem rows12559 : block 12559 400 = [13,17,7,221] := by decide +kernel

theorem rows12959 : block 12959 400 = [13,7,7,17,7,17,19] := by decide +kernel

theorem rows13359 : block 13359 400 = [119,13,133,13,7] := by decide +kernel

theorem rows13759 : block 13759 400 = [17,91,7] := by decide +kernel

theorem rows14159 : block 14159 400 = [7,13,7,7,17,91,19,7] := by decide +kernel

theorem rows14559 : block 14559 400 = [19,13,119,7,17] := by decide +kernel

theorem rows14959 : block 14959 400 = [13,19,7,13] := by decide +kernel

theorem rows15359 : block 15359 159 = [7,17] := by decide +kernel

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
  rw [show block 7759 7759 = block 7759 400 ++ block 8159 7359 from add_block 7759 400 7359, rows7759]
  rw [show block 8159 7359 = block 8159 400 ++ block 8559 6959 from add_block 8159 400 6959, rows8159]
  rw [show block 8559 6959 = block 8559 400 ++ block 8959 6559 from add_block 8559 400 6559, rows8559]
  rw [show block 8959 6559 = block 8959 400 ++ block 9359 6159 from add_block 8959 400 6159, rows8959]
  rw [show block 9359 6159 = block 9359 400 ++ block 9759 5759 from add_block 9359 400 5759, rows9359]
  rw [show block 9759 5759 = block 9759 400 ++ block 10159 5359 from add_block 9759 400 5359, rows9759]
  rw [show block 10159 5359 = block 10159 400 ++ block 10559 4959 from add_block 10159 400 4959, rows10159]
  rw [show block 10559 4959 = block 10559 400 ++ block 10959 4559 from add_block 10559 400 4559, rows10559]
  rw [show block 10959 4559 = block 10959 400 ++ block 11359 4159 from add_block 10959 400 4159, rows10959]
  rw [show block 11359 4159 = block 11359 400 ++ block 11759 3759 from add_block 11359 400 3759, rows11359]
  rw [show block 11759 3759 = block 11759 400 ++ block 12159 3359 from add_block 11759 400 3359, rows11759]
  rw [show block 12159 3359 = block 12159 400 ++ block 12559 2959 from add_block 12159 400 2959, rows12159]
  rw [show block 12559 2959 = block 12559 400 ++ block 12959 2559 from add_block 12559 400 2559, rows12559]
  rw [show block 12959 2559 = block 12959 400 ++ block 13359 2159 from add_block 12959 400 2159, rows12959]
  rw [show block 13359 2159 = block 13359 400 ++ block 13759 1759 from add_block 13359 400 1759, rows13359]
  rw [show block 13759 1759 = block 13759 400 ++ block 14159 1359 from add_block 13759 400 1359, rows13759]
  rw [show block 14159 1359 = block 14159 400 ++ block 14559 959 from add_block 14159 400 959, rows14159]
  rw [show block 14559 959 = block 14559 400 ++ block 14959 559 from add_block 14559 400 559, rows14559]
  rw [show block 14959 559 = block 14959 400 ++ block 15359 159 from add_block 14959 400 159, rows14959]
  rw [rows15359]
  apply by_cover _ _ [7,13,17,19,91,119,133,221,247,1729,5,35,85,95,11305]
  · decide +kernel
  · decide +kernel

end Xinghan.Center23276
