import ThirteenDirectBudget

/-!
# 十二项的完整二行备选

两行都非零时，必为十二项的纯外项极限。两个相反方向各有一条外部直达路径，
两条路径各自指定一个本位初值。不服从它的整个内部选择族在前五次检查即退出。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}


def Setup.outsideRules (P : Setup G v x l f c)
    (σ : Bits G v x l c) (i : K G v x l c) :=
  ∀ τ, σ i ≠ τ i → (∀ a, P.ext i a → P.start τ a = P.start σ a) → P.earlyWitness τ

theorem Setup.two_exteriors (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (s : P.direct fs σ i) (t : P.direct fs τ i) :
    ∃ a b, a ≠ b ∧ P.door fs σ i a ∧ P.door fs τ i b ∧
      P.along σ i p a ∧ P.along τ i p b ∧ P.acts σ i a ∧ P.acts τ i b ∧
      Link (cut G v).edge (P.start τ) (f A) (f C) (x Seat.s) a ∧
      Link (cut G v).edge (P.start σ) (f A) (f C) (x Seat.s) b := by
  obtain ⟨a,u,g,pa,aa⟩ := s
  obtain ⟨b,w,h,pb,ab⟩ := t
  have da := P.along_door surface g pa
  have db := P.along_door surface h pb
  have ca := (P.door_of_frozen surface same same' da).2.1
  have cb := (P.door_of_frozen surface same' same db).2.1
  have no := P.action_forces hs ht.1 diff aa
  have no' := P.action_forces ht hs.1 (Ne.symm diff) ab
  have ma := (P.finite.2 _ _ (P.actual_gate surface g).2.2.1).1
  have mb := (P.finite.2 _ _ (P.actual_gate surface h).2.2.1).1
  exact ⟨a,b,fun e => no (e.symm ▸ P.along_link pb (fun _ _ => rfl)),da,db,pa,pb,aa,ab,
    P.dual_root ht ma (.inl ca) no,P.dual_root hs mb (.inl cb) no'⟩

theorem Setup.direct_roots (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs τ i ≠ 0)
    (small : (fs.flatMap (P.collarAt i)).length < 14) :
    (fs.flatMap (P.collarAt i)).length = 12 ∧
    (P.net fs σ i).natAbs = 10 ∧ (P.net fs τ i).natAbs = 10 ∧
    P.direct fs σ i ∧ P.direct fs τ i ∧ P.lossSite fs σ τ i ∧ P.lossSite fs τ σ i := by
  obtain ⟨_,_,_,_,n,m,lo,_,k⟩ := P.outer_twelve hs ht surface links same same' diff nz nz' (by omega)
  obtain ⟨s,t⟩ := k small
  obtain ⟨_,h⟩ := P.collar_even hs surface i
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nz' (P.net_zero fs h)
  have port {ξ : Bits G v x l c} (live : P.live ξ) (direct : P.direct fs ξ i) :
      ∃ a b, P.gateAt fs i a b ∧ P.port ξ a := by
    obtain ⟨a,b,g,way,d,edge,e⟩ := direct
    have no := (P.opening live edge).1.mp (P.event_hit live edge e)
    have off : ¬ stamp (P.history ξ d) 7 :=
      ((P.collar_clock live (P.collar_symm edge)).sparse 6 e.2.1).1
    exact ⟨a,b,g,no.1,no.2,(Ten.seven_edge (P.collar_pair live edge)
      (P.collar_avoid live edge) (P.collar_avoid live (P.collar_symm edge))).resolve_right off⟩
  obtain ⟨_,_,g,a⟩ := port hs s
  obtain ⟨_,_,r,b⟩ := port ht t
  exact ⟨by omega,n,m,s,t,P.port_losses hs ht surface go go' same same' diff g a,
    P.port_losses ht hs surface go' go same' same (Ne.symm diff) r b⟩

theorem Setup.two_families (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (small : (fs.flatMap (P.collarAt i)).length < 14) :
    P.net fs σ i = 0 ∨ P.net fs τ i = 0 ∨
    (P.outsideRules σ i ∧ P.outsideRules τ i ∧
      P.start (toggleAt i σ) ≠ P.start (toggleAt i τ) ∧
      P.earlyWitness (toggleAt i σ) ∧ P.earlyWitness (toggleAt i τ) ∧
      P.earlyWitness (P.mix i σ τ) ∧ P.earlyWitness (P.mix i τ σ)) := by
  by_cases nz : P.net fs σ i = 0
  · exact .inl nz
  by_cases nt : P.net fs τ i = 0
  · exact .inr (.inl nt)
  obtain ⟨_,_,_,s,t,_⟩ := P.direct_roots hs ht surface links same same' diff nz nt small
  obtain ⟨u,m⟩ := P.bc_iff.mp (P.direct_bc s)
  have ne : P.start (toggleAt i σ) ≠ P.start (toggleAt i τ) := by
    intro eq
    have wrapped := (P.bit_eq (P.owner_tag m).2).mp (congrFun eq u)
    simp [toggleAt,ReturnOrder.set_at] at wrapped
    exact diff wrapped
  exact .inr (.inr ⟨fun _ => P.direct_exit hs s,fun _ => P.direct_exit ht t,ne,
    P.direct_toggle hs s,P.direct_toggle ht t,P.direct_mix hs s diff,
    P.direct_mix ht t (Ne.symm diff)⟩)

end Xinghan.Joint
