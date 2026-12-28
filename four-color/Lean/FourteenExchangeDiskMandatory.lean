import FourteenExchangeDiskModel

/-! 外圈固定，内部任取。U 必为 D，I、V、W 中至少一处为 B，因此两条阻挡路总存在。 -/

namespace Xinghan.Joint.ExchangeDisk

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

open Xinghan.Joint.Completion (tones)
open Xinghan.Kempe (Link Two)
open Point
variable {g : Point → Color} {z : Point}

def standard (g : Point → Color) :=
  Proper disk.edge g ∧ g P = ca ∧ g Q = cb ∧ g R = ca ∧ g S = cc ∧ g T = cd

theorem start (t : Bool) : standard (initial t) :=
  ⟨start_good t,rfl,rfl,rfl,rfl,rfl⟩

theorem palette (x : Color) : x = ca ∨ x = cb ∨ x = cc ∨ x = cd := by
  have p := Bool.eq_false_or_eq_true x.1
  have q := Bool.eq_false_or_eq_true x.2
  have t : (x.1,x.2) = x := rfl
  simp only [ca,cb,cc,cd,tones]
  grind only

theorem forced_d (a : standard g) : g U = cd := by
  obtain ⟨e,p,q,_,s,_⟩ := a
  have b := e U P ⟨.inl .eUP,by simp⟩
  have c := e Q U ⟨.inl .eQU,by simp⟩
  have d := e S U ⟨.inl .eSU,by simp⟩
  have r := palette (g U)
  grind only

theorem middle (a : standard g) : g I = cb ∨ g V = cb ∨ g W = cb := by
  have u := forced_d a
  obtain ⟨e,p,_,_,s,t⟩ := a
  have i := e S I ⟨.inl .eSI,by simp⟩
  have j := e I U ⟨.inl .eIU,by simp⟩
  have k := e V P ⟨.inl .eVP,by simp⟩
  have l := e U V ⟨.inl .eUV,by simp⟩
  have m := e W V ⟨.inl .eWV,by simp⟩
  have n := e I W ⟨.inl .eIW,by simp⟩
  have f := e T W ⟨.inl .eTW,by simp⟩
  have x := palette (g I)
  have y := palette (g V)
  have z := palette (g W)
  grind only

theorem both (a : standard g) :
    Link disk.edge g cb cc Q S ∧ Link disk.edge g cb cd Q T := by
  have d := forced_d a
  have u := middle a
  obtain ⟨_,_,q,_,s,t⟩ := a
  refine ⟨.step (.start (.inl q)) (.inr ⟨.inl .eSQ,by simp⟩) (.inr s),?_⟩
  have b : Link disk.edge g cb cd Q U :=
    .step (.start (.inl q)) (.inl ⟨.inl .eQU,by simp⟩) (.inr d)
  rcases u with i|j|k
  · exact .step (.step b (.inr ⟨.inl .eIU,by simp⟩) (.inl i))
      (.inr ⟨.inl .eTI,by simp⟩) (.inr t)
  · exact .step (.step b (.inl ⟨.inl .eUV,by simp⟩) (.inl j))
      (.inr ⟨.inl .eTV,by simp⟩) (.inr t)
  exact .step (.step b (.inl ⟨.inl .eUW,by simp⟩) (.inl k))
    (.inr ⟨.inl .eTW,by simp⟩) (.inr t)

end Xinghan.Joint.ExchangeDisk
