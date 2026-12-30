import TreeAttach

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

/-- One split, with the left and right fans pointing away from it. -/
def twoFans (i j : ℕ) := fork (fanL i) (fanR j)

theorem fan_pair (T : Shape) (i j : ℕ) (d : deg T = i+1+j) (h : p ≠ q) :
    ∃ s, Strip T p s q ∧ Strip (twoFans i j) p s q := by
  obtain ⟨s,z,t,l,k,u,v,w,f⟩ :=
    schedule T i (by omega) h h (.inl rfl)
  obtain ⟨a,b⟩ := walk_join.mp (walk_strip k)
  have b₁ := left_strip a v.symm u
  have b₂ := right_strip b w f
  have r : t.length = j := by
    have e := strip_len k
    rw [List.length_append,List.length_cons] at e
    omega
  rw [l] at b₁
  rw [r] at b₂
  exact ⟨_,k,.split b₁ b₂ h⟩

theorem two_fans (T : Shape) (i j : ℕ) (d : deg T = i+1+j) :
    shared T (twoFans i j) := by
  obtain ⟨_,a,b⟩ := fan_pair T i j d (show (false,false) ≠ (true,true) by decide)
  exact strip_shared a b

lemma two_fans_deg (T : Shape) (i j : ℕ) (d : deg T = i+1+j) :
    deg T = deg (twoFans i j) := by rw [twoFans,deg,(fan_deg i).1,(fan_deg j).2,d]

theorem nonzero_fans (T : Shape) (i j : ℕ) (d : deg T = i+1+j) :
    ∃ x : Field T, alive x ∧ alive (transport (two_fans_deg T i j d) x) :=
  (shared_iff _).mp (two_fans T i j d)

end Canopy

end Xinghan.Plane
