import TreeTwoFans

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

variable {L M N A B C : Shape} {I J K H : Prop}

/-- The endpoints may differ between the two bracketings. The interior
    positions must have identical colours, in the same order. -/
def meet (T U : Shape) (p q x y : Hue) :=
  ∃ s, Strip T x s y ∧ Strip U p s q

def secure (T U : Shape) (I J : Prop) :=
  ∀ ⦃p q x y⦄, p ≠ q → x ≠ y → guardAt p q x y I J → meet T U p q x y

lemma secure_shared (k : secure T U I J) : shared T U := by
  have h : (false,false) ≠ (true,true) := by decide
  obtain ⟨_,d,e⟩ := k h h (.inl rfl)
  exact strip_shared d e

lemma secure_equal (k : secure T U I J) : deg T = deg U := by
  have h : (false,false) ≠ (true,true) := by decide
  obtain ⟨_,d,e⟩ := k h h (.inl rfl)
  exact (strip_len d).symm.trans (strip_len e)

lemma secure_symm (k : secure T U I J) : secure U T J I := by
  intro p q x y h g w
  have v : guardAt x y p q I J := by
    unfold guardAt at *
    rw [eq_comm (a:=p) (b:=x),eq_comm (a:=q) (b:=y),eq_comm (a:=p) (b:=y),
      eq_comm (a:=q) (b:=x)]
    tauto
  obtain ⟨s,a,b⟩ := k g h v
  exact ⟨s,b,a⟩

lemma walk_entry (k : walk x s z) (e : p ≠ z) (t : p ∉ s) : walk p s z := by
  cases s with
  | nil => exact e
  | cons a s =>
    rw [walk] at k ⊢
    exact ⟨fun h => t (List.mem_cons.mpr (.inl h)),k.2⟩

lemma walk_exit (k : walk z s y) (e : z ≠ q) (t : q ∉ s) : walk z s q := by
  induction s using List.reverseRecOn with
  | nil => exact e
  | append_singleton s a _ =>
    rw [walk_join] at k ⊢
    rw [List.mem_append,List.mem_singleton,not_or] at t
    exact ⟨k.1,Ne.symm t.2⟩

theorem secure_fans (T : Shape) (i j : ℕ) (d : deg T = i+1+j) :
    secure T (twoFans i j) (flags T i).1 (flags T i).2 := by
  intro p q x y h g a
  obtain ⟨s,z,t,l,k,u,v,w,f⟩ := schedule T i (by omega) h g a
  obtain ⟨m,n⟩ := walk_join.mp (walk_strip k)
  have b₁ := left_strip (walk_entry m v.symm u) v.symm u
  have b₂ := right_strip (walk_exit n w f) w f
  have r : t.length = j := by
    have e := strip_len k
    rw [List.length_append,List.length_cons] at e
    omega
  rw [l] at b₁
  rw [r] at b₂
  exact ⟨_,k,.split b₁ b₂ h⟩

lemma secure_leaf (I J : Prop) : secure leaf leaf I J :=
  by intro p q x y h g _; exact ⟨[],.base g,.base h⟩

theorem secure_fork (m : secure l A I J) (n : secure r B K H) :
    secure (fork l r) (fork A B) False False := by
  intro p q x y h g t
  obtain ⟨z,i,j,k,w⟩ := two_spares t
  obtain ⟨a,f,c⟩ := m k.symm i.symm (.inr (.inl rfl))
  obtain ⟨b,e,d⟩ := n w j (.inl rfl)
  exact ⟨_,.split f e g,.split c d h⟩

end Canopy

end Xinghan.Plane
