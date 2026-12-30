import TreeInterface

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


theorem graft_exists (h : F.length = deg R + 1) : ∃ U, Graft R F U := by
  induction R generalizing F with
  | leaf =>
    simp only [deg] at h
    obtain ⟨T,rfl⟩ := List.length_eq_one_iff.mp h
    exact ⟨_,.tip T⟩
  | fork l r il ir =>
    rw [deg] at h
    obtain ⟨L,w⟩ := il (F:=F.take (deg l+1)) (by rw [List.length_take]; omega)
    obtain ⟨R,t⟩ := ir (F:=F.drop (deg l+1)) (by rw [List.length_drop]; omega)
    have g := Graft.pair w t
    rw [List.take_append_drop] at g
    exact ⟨_,g⟩

def Opens (J : List Digit → Digit → Prop) (S : Shape) :=
  ∃ u a, Run S u a ∧ J u a

theorem inside_open (h : Graft H F B) :
    shared A B ↔ Opens (InsideOpen A F) H := by
  constructor
  · rintro ⟨_,r,s⟩
    obtain ⟨a,g⟩ := parses_run.mp r
    obtain ⟨b,t⟩ := parses_run.mp s
    obtain rfl := run_unique g t
    obtain ⟨u,v,w⟩ := unmount h t
    exact ⟨u,_,v,_,g,w⟩
  rintro ⟨u,a,t,x,g,w⟩
  exact ⟨x,parses_run.mpr ⟨a,g⟩,parses_run.mpr ⟨a,mount h t w⟩⟩

theorem outside_open :
    shared (fit P H) R ↔ Opens (OutsideOpen P R) H := by
  constructor
  · rintro ⟨_,r,s⟩
    obtain ⟨a,g⟩ := parses_run.mp r
    obtain ⟨b,t⟩ := parses_run.mp s
    obtain rfl := run_unique g t
    obtain ⟨p,u,q,d,h,rfl,k,e⟩ := unplug P g
    exact ⟨u,d,k,p,q,_,h,e _ _ (.tip d),t⟩
  rintro ⟨u,a,t,p,q,b,l,g,w⟩
  exact ⟨_,parses_run.mpr ⟨b,fill_run l g t⟩,parses_run.mpr ⟨b,w⟩⟩

end Canopy

end Xinghan.Plane
