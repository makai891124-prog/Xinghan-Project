import TreeWord

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

lemma steps_fork (x : Field (fork l r)) :
    steps (fork l r) x =
    steps l (lhs x) ++ cross x :: steps r (rhs x) := rfl

lemma pivot_shift (x : Field (fork l r)) (a : Digit) :
    a + fringeL (fork l r) x + (steps l (lhs x)).sum + cross x =
      (a - pivot x) + fringeL r (rhs x) := by
  rw [fringeL,sum_steps,cross]
  calc
    _ = a + (pivot x + pivot x) + fringeL r (rhs x) := by abel
    _ = _ := by rw [third_zero,sub_eq_add_neg]

theorem labels_eq (T : Shape) (x : Field T) (a : Digit) :
    labels T x a = plot (a + fringeL T x) (steps T x) := by
  induction T generalizing a with
  | leaf => simp [labels,fringeL,steps,tape,plot]
  | fork l r il ir =>
    rw [labels,il,ir,steps_fork,plot_joint,pivot_shift,fringeL,add_assoc]

theorem word_eq_iff (h : deg T = deg U) (x : Field T) (y : Field U) (a b : Digit) :
    labels T x a = labels U y b ↔
      a + fringeL T x = b + fringeL U y ∧ transport h x = y := by
  rw [labels_eq,labels_eq,transport_iff]
  exact ⟨plot_inj _ _ _ _,fun g => by rw [g.1,g.2]⟩

def parses (T : Shape) (w : List Digit) := ∃ x : Field T, alive x ∧ ∃ a, labels T x a = w
def shared (T U : Shape) := ∃ w, parses T w ∧ parses U w

theorem shared_iff (h : deg T = deg U) :
    shared T U ↔ ∃ x : Field T, alive x ∧ alive (transport h x) := by
  constructor
  · rintro ⟨w,⟨x,p,a,rfl⟩,y,q,b,u⟩
    have k := ((word_eq_iff h x y a b).mp u.symm).2
    exact ⟨x,p,k.symm ▸ q⟩
  rintro ⟨x,p,q⟩
  let b := fringeL T x - fringeL U (transport h x)
  refine ⟨labels T x 0,⟨x,p,0,rfl⟩,transport h x,q,b,?_⟩
  symm
  exact (word_eq_iff h _ _ _ _).mpr ⟨by unfold b; abel,rfl⟩

end Canopy

end Xinghan.Plane
