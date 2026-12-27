import ThirteenStarCalibrate

/-! 单边两端各有六个相异的 AD 邻点，方向和具体位置都由真实面表给出。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


variable (t : StarRun P Q R j p₀ q₀)

theorem StarRun.free_arm (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (comp : t.flip.complete_arm fs z u)
    (free : (t.front z).mid.insideBC) : t.regular fs u z := by
  obtain ⟨q,p,a,b,d,e,h,i,⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇⟩,entries,first,last⟩ := comp
  have both : t.flip.complete_arm fs z u :=
    ⟨q,p,a,b,d,e,h,i,⟨s₁,s₂,s₃,s₄,s₅,s₆,s₇⟩,entries,first,last⟩
  have left := cyclic_next (cyclic_next s₇)
  have right := cyclic_next s₁
  let R := (t.front i).rise (t.front z)
  let D := fun y => if y = z then (t.flip.front u).calibrated (t.flip.front z) R else t.angle u y
  refine ⟨D,surf,len,p,q,⟨_,left⟩,?_⟩
  intro y w m
  have s := t.aligned surf len m (.inl p.1.1)
  have ne {v} (k : (P.frame v).ad) : v ≠ z := fun eq => t.flip.no_outer q.1 (eq ▸ k)
  obtain ⟨ey,ew⟩ := t.other_end surf len p q m
  rcases ey with ad|rfl
  · rcases ew with dw|rfl
    · have act := ViewPair.dial_two s p.1.2 (t.outer_now ad) (t.outer_now dw)
      simpa only [D,angle,ne dw,ne ad,ite_false,unitOf,dw,ite_true,Int.mul_one] using act
    have no := t.flip.no_outer q.1
    have e : R = (t.front y).rise (t.front w) := t.relay surf len both free left m
    have act := ViewPair.leave_fixed s p.1.2 (t.outer_now ad) (t.front_bc q.1.1)
    simp only [D,ne ad,ite_false,ite_true,unitOf,no,Int.mul_zero,Int.sub_zero,e]
    exact act
  have dw := P.gap_outer surf t.out p.1.1 q.1.1 m
  have e : (t.front w).rise (t.front y) = R :=
    (t.relay surf len both free m right).trans (t.relay surf len both free left right).symm
  have act := ViewPair.enter_fixed s p.1.2 (t.front_bc q.1.1) (t.outer_now dw) q.2.2.2.1
  rw [e] at act
  simp only [D,ne dw,ite_false,ite_true,unitOf,dw,Int.mul_one]
  exact act

theorem StarRun.whole_fan (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (k : t.site fs u) (q : t.flip.site fs z)
    (m : ∃ a, CyclicFace fs u z a) : t.complete_arm fs u z := by
  by_cases r : t.scale fs u = 1
  · exact t.complete (t.normal_arm surf len k q m r)
  have exc : t.exceptional fs u := by
    apply byContradiction
    intro no
    exact r (by simp [scale,no])
  obtain ⟨y,a,ua,on,free⟩ := exc
  have b := t.blue_step k.1 on (edges_of_cyclic surf ua).1
  have eq := t.flip.unique_blue surf len b ⟨_,_,cyclic_next ua⟩ q.1 q.2.1
  subst y
  have g : t.flip.scale fs z = 1 := by unfold scale; exact ite_eq_left (Or.inl free)
  have other := P.across surf k.1.1 ua
  obtain ⟨d,ad⟩ := other
  have rev := t.flip.normal_arm surf len q k ⟨_,cyclic_next (cyclic_next ad)⟩ g
  obtain ⟨_,cert⟩ := t.free_arm surf len (t.flip.complete rev) free
  exact t.complete cert

theorem StarRun.two_fans (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (len : (P.star j fs).length = 12) :
    ∃ u z, u ≠ z ∧ (cut G v).edge u z ∧ (∀ y, P.onBit j y ↔ y = u ∨ y = z) ∧
      t.complete_arm fs u z ∧ t.flip.complete_arm fs z u := by
  obtain ⟨u,z,n,edge,p,q,k⟩ := t.single_edge surf links len
  exact ⟨u,z,n,edge,k,t.whole_fan surf len p q (edge_seen surf links p.2.1 edge p.1.1),
    t.flip.whole_fan surf len q p (edge_seen surf links q.2.1 ((cut G v).symm edge) q.1.1)⟩

end Xinghan.Joint
