import TenExact

/-!
# 总绕数二留下的两个互斥选择

内项只可能来自混合表。外项非零时两份记录的每一对 BD 路
都受同一失去入口的两条根路径约束。条件足够时得到精确归零。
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

theorem Setup.uniform_inner (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (uniform : P.synced fs σ i ∨ P.opposed fs σ i) :
    P.innerSum fs σ i true = 0 := by
  have id := P.integer_balance hs surface go true
  rcases uniform with on' | off
  · have eq : P.outerSum fs σ i = 0 := by
      apply SignCube.sum_zero
      rintro ⟨a,b⟩ m
      exact ite_eq_left (show P.alignedAt σ a from on' _ _ m)
    have := P.synced_zero hs surface on'
    omega
  · have eq : P.outerSum fs σ i = lineSum (P.flow σ) (fs.flatMap (P.collarAt i)) := by
      unfold Setup.outerSum lineSum
      congr 1
      apply List.map_congr_left
      rintro ⟨a,b⟩ m
      exact ite_eq_right (show ¬ P.alignedAt σ a from off _ _ m)
    have := P.flow_net hs surface go off
    omega

def Setup.thinSeam (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  ∀ a es, Travel (P.innerStep fs σ i) a a es → (es.map Prod.fst).Nodup → es.length < 10

def Setup.light (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  (P.synced fs σ i ∨ P.opposed fs σ i) ∨ (P.noLong i ∨ P.missingLevel σ i) ∨ P.thinSeam fs σ i

theorem Setup.light_zero (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (small : P.light fs σ i) : P.innerSum fs σ i true = 0 := by
  rcases small with h|h|h
  · exact P.uniform_inner hs surface go h
  · exact P.inner_vanish hs surface go h
  · apply byContradiction
    intro nz
    obtain ⟨a,es,t,nd,_,size,_⟩ := P.nonzero_coil hs surface go nz
    exact Nat.not_lt.mpr size (h a es t nd)

theorem Setup.roads_zero (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (safe : P.roadEscape σ i) (small : P.light fs σ i) : P.net fs σ i = 0 := by
  by_cases stay : P.out σ i = σ i
  · exact P.net_zero fs stay
  rw [P.integer_balance hs surface stay true,P.only_inner hs ht surface safe,
    P.light_zero hs surface stay small]
  rfl

def Setup.fork (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  (¬ 2 ∣ P.outerSum fs σ i ∧ 2 ∣ P.innerSum fs σ i true ∧ P.dividesRoads σ i) ∨
  (2 ∣ P.outerSum fs σ i ∧ ¬ 2 ∣ P.innerSum fs σ i true ∧ ¬ P.light fs σ i ∧
    ∃ a es, Travel (P.innerStep fs σ i) a a es ∧ (es.map Prod.fst).Nodup ∧
      (¬ 2 ∣ lineSum (P.debt σ true) es) ∧ 10 ≤ es.length ∧
      ∀ k : Int, ∃ u ∈ es.map Prod.fst, (P.coilLevel σ u - k) % 10 = 0)

theorem Setup.odd_fork (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (odd : ¬ 20 ∣ P.net fs σ i) : P.fork fs σ i := by
  have go : P.out σ i ≠ σ i := fun stay => odd (by rw [P.net_zero fs stay]; exact Int.dvd_zero _)
  have eq := P.integer_balance hs surface go true
  by_cases even : 2 ∣ P.outerSum fs σ i
  · have k : ¬ 2 ∣ P.innerSum fs σ i true := by omega
    exact .inr ⟨even,k,fun h => k (by rw [P.light_zero hs surface go h]; exact Int.dvd_zero _),
      P.inner_ten_cycle hs surface go k⟩
  · exact .inl ⟨even,by omega,(P.road_pair hs ht surface (by omega)).1⟩

theorem Setup.boundary_alternative (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs) :
    ∃ i ∈ P.bc, P.out σ i ≠ σ i ∧ (∃ r : Int, P.net fs σ i = 20 * r + 10) ∧
      (P.exitAt (toggleAt i σ) ∨ (P.live (toggleAt i σ) ∧
        (∃ n : Nat, 4 ≤ n ∧ (fs.flatMap (P.collarAt i)).length = 2 * n) ∧ P.fork fs σ i)) := by
  obtain ⟨i,mi,go,⟨r,h⟩,alt⟩ := P.long_or_exit hs surface links
  refine ⟨i,mi,go,⟨r,h⟩,?_⟩
  rcases alt with big|exit
  · by_cases ht : P.live (toggleAt i σ)
    · exact .inr ⟨ht,big,P.odd_fork hs ht surface (by omega)⟩
    · exact .inl (P.exit_of_dead ht)
  · exact .inl exit

/-- 大表只需在该位翻动之后仍受阻时给出路径与内圈证书。 -/
def Setup.coveredAt (P : Setup G v x l f c) (fs : List (Ten.Face V)) (σ : Bits G v x l c) :=
  ∀ i ∈ P.bc, 8 ≤ (fs.flatMap (P.collarAt i)).length → P.live (toggleAt i σ) →
    P.roadEscape σ i ∧ P.light fs σ i

theorem Setup.roads_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (cover : P.coveredAt fs σ) : P.exitAt σ ∨ ∃ i ∈ P.bc, P.exitAt (toggleAt i σ) := by
  by_cases hs : P.live σ
  · obtain ⟨i,m,_,⟨r,eq⟩,e⟩ := P.boundary_alternative hs surface links
    refine .inr ⟨i,m,?_⟩
    rcases e with done'|⟨ht,⟨n,b,h⟩,_⟩
    · exact done'
    obtain ⟨safe,small⟩ := cover i m (by omega) ht
    have := P.roads_zero hs ht surface safe small
    omega
  · exact .inl (P.exit_of_dead hs)

theorem Setup.roads_double (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (cover : P.coveredAt fs σ) : DoubleUse G v := by
  rcases P.roads_exit surface links cover with p|⟨_,_,p⟩ <;> exact P.wins p

end Xinghan.Joint
