import SixParity
import SixOrient

/-!
# 六条对边，两份实现

单份实现若有非零贡献，净量只能是 ±10，翻动该分量就有出口。
因而只要两份实现均受阻，六项以内的净量就为零。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

theorem Setup.ring6_zero (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (R : P.ring6 fs i a b d e g h) :
    P.net fs σ i = 0 := by
  have aux {r t u z w y} (Q : P.ring6 fs i r t u z w y) (p : stamp (P.history σ r) 0) :
      P.net fs σ i = 0 := by
    by_cases q : stamp (P.history σ r) 7
    · exact P.synced_zero hs surface (P.six_synced hs surface Q p q)
    · exact byContradiction fun nz => P.opposite6_dead hs surface links Q nz p q ht
  obtain ⟨ab,bd,_⟩ := P.ring6_edges surface R
  rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab) (P.collar_avoid hs bd) with r|r
  · exact aux R r
  · exact aux (P.rotate6 R) r

/-- 反向边对的数值贡献相消。四边严格界和模十定理一起排除了余量。 -/
theorem Setup.split6_even_zero (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.split6 fs i a b d e g h) :
    P.net fs σ i = 0 := by
  obtain ⟨ab,bd,de,ea,_⟩ := P.split6_edges surface R
  have up := P.four_edges hs ab bd de ea
  have low := P.four_edges hs (P.collar_symm ea) (P.collar_symm de)
    (P.collar_symm bd) (P.collar_symm ab)
  rw [P.weight_skew σ a e,P.weight_skew σ e d,P.weight_skew σ d b,P.weight_skew σ b a] at low
  have eq := P.split6_sum hs surface R
  have div := P.net_ten hs surface i
  omega

theorem Setup.six_exception (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (small : (fs.flatMap (P.collarAt i)).length ≤ 6)
    (nz : P.net fs σ i ≠ 0) :
    (P.net fs σ i = 10 ∨ P.net fs σ i = -10) ∧ ¬ P.live (toggleAt i σ) ∧
    ∃ r t u w y z, P.ring6 fs i r t u w y z ∧
      (P.opposite6 σ r t u w y z ∨ P.opposite6 σ u t r z y w) := by
  obtain ⟨a,b,d,e,g,h,R|split,p⟩ := P.six_cases hs surface links small nz
  case inr => exact (nz (P.split6_even_zero hs surface split)).elim
  have q : ¬ stamp (P.history σ a) 7 :=
    fun t => nz (P.synced_zero hs surface (P.six_synced hs surface R p t))
  exact ⟨P.opposite6_ten hs surface R nz p q,P.opposite6_dead hs surface links R nz p q,
    P.opposite6_pattern hs surface R nz p q⟩

theorem Setup.six_zero (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (small : (fs.flatMap (P.collarAt i)).length ≤ 6) : P.net fs σ i = 0 :=
  byContradiction fun nz => (P.six_exception hs surface links small nz).2.1 ht

theorem Setup.six_escape (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (small : (fs.flatMap (P.collarAt i)).length ≤ 6)
    (nz : P.net fs σ i ≠ 0) : P.exitAt (toggleAt i σ) :=
  P.exit_of_dead (P.six_exception hs surface links small nz).2.1

theorem Setup.six_cross (P : Setup G v x l f c) (hs : P.live σ)
    (hi : P.live (toggleAt i σ)) (hj : P.live (toggleAt j σ))
    (hij : P.live (toggleAt i (toggleAt j σ)))
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (one : (fs.flatMap (P.collarAt i)).length ≤ 6 ∨ (fs.flatMap (P.collarAt j)).length ≤ 6) :
    P.crossNet fs σ i j = 0 := by
  have hji : P.live (toggleAt j (toggleAt i σ)) := by
    by_cases h : j = i
    · subst j; exact hij
    · rw [toggle_comm h]; exact hij
  rcases one with p|p
  · simp [Setup.crossNet,P.six_zero hs hi surface links p,
      P.six_zero hj hij surface links p]
  · simp [Setup.crossNet,P.six_zero hs hj surface links p,
      P.six_zero hi hji surface links p]

theorem Setup.long_pair8 (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (bad : ¬ DoubleUse G v) (cross : P.crossNet fs σ i j ≠ 0) :
    ∀ k, k = i ∨ k = j → ∃ n : Nat, 4 ≤ n ∧ (fs.flatMap (P.collarAt k)).length = 2 * n := by
  have stuck (s) : P.live s := byContradiction fun n => bad (P.wins (P.exit_of_dead n))
  have lim := not_or.mp (mt (P.six_cross (stuck σ) (i := i) (j := j) (stuck _) (stuck _)
    (stuck _) surface links) cross)
  intro k mem
  obtain ⟨n,eq⟩ := P.collar_even (stuck σ) surface k
  refine ⟨n,?_,eq⟩
  rcases mem with rfl|rfl <;> omega

theorem Setup.eight_sum (P : Setup G v x l f c) (hs : P.live σ)
    (flips : ∀ i ∈ P.bc, P.live (toggleAt i σ))
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs) :
    ((P.bc.filter fun i => decide (8 ≤ (fs.flatMap (P.collarAt i)).length)).map
      (P.net fs σ)).sum = 10 := by
  have same (L : List (K G v x l c)) (sub : ∀ i ∈ L, i ∈ P.bc) :
      ((L.filter fun i => decide (8 ≤ (fs.flatMap (P.collarAt i)).length)).map
        (P.net fs σ)).sum = (L.map (P.net fs σ)).sum := by
    induction L with
    | nil => rfl
    | cons k L ih =>
      rw [List.filter_cons,List.map_cons,List.sum_cons]
      have tail := ih (fun _ m => sub _ (List.mem_cons_of_mem _ m))
      split
      · rw [List.map_cons,List.sum_cons,tail]
      next n =>
        have lt := Nat.lt_of_not_ge fun h => n (decide_eq_true h)
        obtain ⟨r,eq⟩ := P.collar_even hs surface k
        have z := P.six_zero hs (flips k (sub _ (by simp))) surface links (by omega)
        rw [tail,z,Int.zero_add]
  exact (same P.bc (fun _ m => m)).trans (P.net_sum hs surface)

theorem Setup.six_local_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (small : ∀ k ∈ P.bc, (fs.flatMap (P.collarAt k)).length ≤ 6)
    (s : Bits G v x l c) : P.exitAt s ∨ ∃ i ∈ P.bc, P.exitAt (toggleAt i s) := by
  by_cases hs : P.live s
  · right
    apply byContradiction
    intro no
    have zero : (P.bc.map (P.net fs s)).sum = 0 := by
      apply SignCube.sum_zero
      intro k m
      exact byContradiction fun nz => no ⟨k,m,P.six_escape hs surface links (small k m) nz⟩
    rw [P.net_sum hs surface] at zero
    contradiction
  · exact .inl (P.exit_of_dead hs)

theorem Setup.six_double (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (small : ∀ k ∈ P.bc, (fs.flatMap (P.collarAt k)).length ≤ 6) :
    DoubleUse G v := by
  rcases P.six_local_exit surface links small (fun _ => false) with p|⟨_,_,p⟩ <;>
    exact P.wins p

end Xinghan.Joint
