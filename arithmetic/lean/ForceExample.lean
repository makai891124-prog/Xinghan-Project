import ForceTrack

namespace Xinghan.Force
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset
open scoped Classical

variable {x y u v r p q s t m n k d h l : ℕ} {U V S T F : Finset ℕ}

theorem example_twenty : Ray 20 17 ∧ Ray 20 9 ∧
    (∀ n k S, Track 17 9 n k S → k%2=1) ∧ ∃ S, Track 17 9 2 1 S := by
  have a : Ray 20 17 := by unfold Ray;decide
  have b : Ray 20 9 := by unfold Ray;decide
  have c : Ray 17 14 := by unfold Ray;decide
  have d : Ray 14 9 := by unfold Ray;decide
  exact ⟨a,b,fun _ _ _ z => z.parity,_,Track.cons c (Track.cons d (.stop _))⟩

theorem mod_five {w : ℕ} (a : u%5=2 ∨ u%5=3) (b : v%5=2 ∨ v%5=3)
    (p : Ray u (w+3)) (q : Ray (w+3) w) (d : Ray w v)
    (m : w+3+5 < u) (j : v+5 < w) : False := by
  have f (t : ℕ) (z : t.Prime) (l : 5<t) : t%5≠0 := by
    intro k
    rcases (Nat.dvd_prime z).mp (Nat.dvd_of_mod_eq_zero k) with e|e <;> omega
  have t := f _ p.2.1 (by omega)
  have s := f _ p.2.2 (by omega)
  have i := f _ q.2.1 (by omega)
  have g := f _ d.2.1 (by omega)
  have h := f _ d.2.2 (by omega)
  have k : w%5=0 ∨ w%5=1 ∨ w%5=2 ∨ w%5=3 ∨ w%5=4 := by omega
  rcases k with z|z|z|z|z <;> omega

end Xinghan.Force
