import TreeSpokes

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

variable {h h' : List Digit → ℤ}

variable {J K : List Digit → Digit → Prop} {W₀ : List Digit → Digit → ℤ}

variable {aa bb cc dd : Fin 5 → Prop} {i₀ : Fin 5}


theorem spokes_adjacent {e₀ : Digit} (t : Spokes J a b c d e₀) (s : SymmetricPorts J) :
    ∃ i, adjacent5 J i := by
  by_contra h
  have start := one_spoke t s h
  have j := one_spoke (move_spokes t) (shift_symm s) (move_empty h)
  have k := one_spoke (move_spokes (move_spokes t)) (shift_symm (shift_symm s))
    (move_empty (move_empty h))
  have l := one_spoke (move_spokes (move_spokes (move_spokes t)))
    (shift_symm (shift_symm (shift_symm s))) (move_empty (move_empty (move_empty h)))
  have m := one_spoke (move_spokes (move_spokes (move_spokes (move_spokes t))))
    (shift_symm (shift_symm (shift_symm (shift_symm s))))
    (move_empty (move_empty (move_empty (move_empty h))))
  rcases start with v|v
  · have x := l.resolve_left (fun p => t.cd (v.symm.trans p.symm))
    have y := m.resolve_right (fun p => t.ea (p.trans v.symm))
    exact t.de (x.trans y.symm)
  have x := j.resolve_left (fun p => t.ab (v.trans p.symm))
  have y := k.resolve_right (fun p => t.cd (p.trans v))
  exact t.bc (x.trans y.symm)

def WheelOpen (J : List Digit → Digit → Prop) :=
  ∃ u a t b, J u a ∧ Run (fanR 4) (u ++ [t]) b ∧ a ≠ t ∧ -a-t = b

lemma last_turn : ∀ a b : Digit, a ≠ b → -a-b ≠ b ∧ -(-a-b)-b = a := by decide

lemma right_branch (t : Run (fanR (n+1)) x a) :
    ∃ b y, x = (-a-b)::y ∧ a ≠ b ∧ Run (fanR n) y b := by
  cases t with
  | join i j k =>
    cases i
    obtain ⟨m,f⟩ := last_turn _ _ k
    exact ⟨_,_,by rw [f]; rfl,m,j⟩

theorem wheel_adjacent (h : WheelOpen J) (s : SymmetricPorts J) :
    ∃ i, adjacent5 J i := by
  obtain ⟨u,m,t,a,r,f,z,rfl⟩ := h
  obtain ⟨b,x,e,i,p⟩ := right_branch f
  obtain ⟨c,y,rfl,j,q⟩ := right_branch p
  obtain ⟨d,v,rfl,k,w⟩ := right_branch q
  obtain ⟨g,l,rfl,n,o⟩ := right_branch w
  cases o
  change u ++ [t] = [-(-m-t)-b,-b-c,-c-d,-d-g] ++ [g] at e
  have eq := congrArg List.length e
  rw [List.length_append,List.length_append,List.length_singleton,List.length_singleton] at eq
  obtain ⟨rfl,sing⟩ := List.append_inj e (Nat.add_right_cancel eq)
  obtain rfl := List.singleton_inj.mp sing
  obtain ⟨aa,bb⟩ := triangle_turn _ _ z
  exact spokes_adjacent ⟨i,j,k,n,aa,by rw [bb]; exact r⟩ s

end Canopy

end Xinghan.Plane
