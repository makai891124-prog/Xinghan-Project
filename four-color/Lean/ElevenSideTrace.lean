import ElevenSideReturn

/-!
# 任意一类第三点都必须有两份可区分的时间记录

给每条交界边任选一个第三点。若这些点对内点读出的传递函数
完全相同，内边余项就是一个整数势差。可在同一次重新标定中
分别只取变色点或只取保色点。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Shadow.Seat
open Xinghan.Kempe (Walk Link Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b y z u w : V}
  {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time)

/-- 只取传递函数实际使用的四个读数。 -/
def thirdMarks (r : Time → Ink) : Prop × Prop × Prop × Prop :=
  (stamp r 4,stamp r 1,pulseAt r 4,pulseAt r 5)

theorem third_equal {r s t : Time → Ink} (h : thirdMarks r = thirdMarks s) :
    passEdge r t = passEdge s t := by
  simp only [thirdMarks,Prod.mk.injEq] at h
  simp only [passEdge,h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem Setup.bridge_debt (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (step : P.innerStep fs σ i y z) :
    signedMark true (P.history σ y) + P.bridgeField σ i y z - signedMark true (P.history σ z)
      = 2 * P.debt σ true y z := by
  obtain ⟨u,h,out,uy,yz,zu⟩ := P.inner_triangle surface step
  have m := P.whole_two true hs go uy yz zu out step.1 step.2.1
  simp only [Setup.wholeField,step.1,step.2.1,out,ite_true,ite_false,
    Setup.wholePass,h,Setup.charge] at m
  omega

def Setup.thirdContact (P : Setup G v x l f c) (fs : List (Ten.Face V)) (σ : Bits G v x l c)
    (i : K G v x l c) (u : V) :=
  ∃ y z, P.innerStep fs σ i y z ∧ (cut G v).edge u y ∧ (cut G v).edge z u ∧
    (CyclicFace fs u y z ∨ CyclicFace fs u z y)

theorem Setup.third_flat (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (T : Time → Ink)
    (cover : ∀ y z, P.innerStep fs σ i y z → ∃ a,
      (cut G v).edge a y ∧ (cut G v).edge z a ∧ thirdMarks (P.history σ a) = thirdMarks T) :
    P.innerSum fs σ i true = 0 := by
  apply P.inner_exact hs surface
  refine ⟨fun y => (passEdge T (P.history σ y) - signedMark true (P.history σ y)) / 2,?_⟩
  intro y z e
  obtain ⟨a,ay,za,m⟩ := cover y z e
  obtain ⟨_,_,_,_,yz,_⟩ := P.inner_triangle surface e
  have oa : P.owner a ≠ some i := fun h => P.not_three_owners ay yz za h e.1 e.2.1
  have j := P.bridge_two hs go ay yz za oa e.1 e.2.1
  have k := P.bridge_debt hs surface go e
  have u : P.bridgeField σ i a y = passEdge T (P.history σ y) := by
    simp only [Setup.bridgeField,oa,e.1,ite_false,ite_true,third_equal m]
  have w : P.bridgeField σ i a z = passEdge T (P.history σ z) := by
    simp only [Setup.bridgeField,oa,e.2.1,ite_false,ite_true,third_equal m]
  dsimp only
  omega

theorem Setup.third_diverse (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (nz : P.innerSum fs σ i true ≠ 0)
    (R : V → Prop)
    (cover : ∀ y z, P.innerStep fs σ i y z → ∃ a, (cut G v).edge a y ∧ (cut G v).edge z a ∧
      (CyclicFace fs a y z ∨ CyclicFace fs a z y) ∧ R a) :
    ∃ a b, P.thirdContact fs σ i a ∧ P.thirdContact fs σ i b ∧ R a ∧ R b ∧
      thirdMarks (P.history σ a) ≠ thirdMarks (P.history σ b) := by
  apply byContradiction
  intro no
  by_cases ex : ∃ a, P.thirdContact fs σ i a ∧ R a
  · obtain ⟨a,ka,ra⟩ := ex
    apply nz
    apply P.third_flat hs surface go (P.history σ a)
    intro y z e
    obtain ⟨b,by',zb,f',rb⟩ := cover y z e
    exact ⟨b,by',zb,byContradiction fun ne => no ⟨b,a,⟨y,z,e,by',zb,f'⟩,ka,rb,ra,ne⟩⟩
  apply nz
  apply P.third_flat hs surface go (fun _ => A)
  intro y z e
  obtain ⟨a,ay,za,g,ra⟩ := cover y z e
  exact (ex ⟨a,⟨y,z,e,ay,za,g⟩,ra⟩).elim

theorem Setup.third_reset_diverse (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (nz : P.innerSum fs σ i true ≠ 0) (keep : Prop) :
    ∃ a b, P.thirdContact fs σ i a ∧ P.thirdContact fs σ i b ∧
      (P.start (P.resetSide σ) a = P.start σ a ↔ keep) ∧
      (P.start (P.resetSide σ) b = P.start σ b ↔ keep) ∧
      thirdMarks (P.history σ a) ≠ thirdMarks (P.history σ b) := by
  apply P.third_diverse hs surface go nz (fun u => P.start (P.resetSide σ) u = P.start σ u ↔ keep)
  intro y z e
  obtain ⟨a,b,_,_,ay,za,by',zb,u,w,m,n⟩ := P.reset_coil hs surface e
  by_cases h : P.rSide y ↔ keep
  · exact ⟨a,ay,za,u,m.trans h⟩
  · exact ⟨b,by',zb,w,n.trans (by grind only)⟩

theorem Setup.third_side_diverse (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (nz : P.innerSum fs σ i true ≠ 0) (side : Prop) :
    ∃ a b, P.thirdContact fs σ i a ∧ P.thirdContact fs σ i b ∧
      (P.alignedAt σ a ↔ side) ∧ (P.alignedAt σ b ↔ side) ∧
      thirdMarks (P.history σ a) ≠ thirdMarks (P.history σ b) := by
  apply P.third_diverse hs surface go nz (fun u => P.alignedAt σ u ↔ side)
  intro y z e
  obtain ⟨a,b,m,n,ay,za,by',zb,u,w,_,_⟩ := P.reset_coil hs surface e
  by_cases h : side
  · exact ⟨a,ay,za,u,iff_of_true m h⟩
  · exact ⟨b,by',zb,w,iff_of_false n h⟩

end Xinghan.Joint
