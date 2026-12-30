import TreeSeam

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {R H Z : Shape} {F Gs Fs Ks : List Shape}
variable {u v y₁ y₂ p q e f g : List Digit} {d : Digit}


lemma seam_join (h : Seam P A R U F m)
    (i : InsideOpen A F u a) (j : OutsideOpen P R u a) :
    shared (fit P A) U := by
  obtain ⟨x,r,s⟩ := i
  obtain ⟨p,q,b,l,t,g,w⟩ := outside_length j h.room
  exact ⟨p ++ x ++ q,parses_run.mpr ⟨b,fill_run l g r⟩,
    parses_run.mpr ⟨b,mount h.attach w (seam_fit l t s)⟩⟩

theorem seam_iff (h : Seam P A R U F m) :
    shared (fit P A) U ↔ ∃ u a, InsideOpen A F u a ∧ OutsideOpen P R u a := by
  refine ⟨?_,fun ⟨_,_,i,j⟩ => seam_join h i j⟩
  rintro ⟨x,g,s⟩
  obtain ⟨b,r⟩ := parses_run.mp g
  obtain ⟨c,t⟩ := parses_run.mp s
  obtain rfl := run_unique r t
  obtain ⟨v,w,f⟩ := unmount h.attach t
  obtain ⟨p,y,q,u,rfl,rfl,i,_,j⟩ := seam_cut f
  obtain ⟨p',z,q',a,k,e,l,d⟩ := unplug P r
  have yy : y.length = z.length := (forest_size j).2.trans (h.wide.trans (card_run l).symm)
  obtain ⟨rfl,rfl,rfl⟩ := compare_parts e (i.trans k.symm) yy
  exact ⟨u,a,⟨_,l,j⟩,_,_,_,i,d _ _ (.tip a),w⟩

end Canopy

end Xinghan.Plane
