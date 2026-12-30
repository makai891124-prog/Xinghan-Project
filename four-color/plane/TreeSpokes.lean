import TreeCapAtOne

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


/-- One central vertex, with five nonzero spoke labels. -/
structure Spokes (J : List Digit → Digit → Prop) (a b c d e : Digit) : Prop where
  ab : a ≠ b
  bc : b ≠ c
  cd : c ≠ d
  de : d ≠ e
  ea : e ≠ a
  rim : J [-a-b,-b-c,-c-d,-d-e] (-e-a)

variable {e₀ : Digit}

lemma move_spokes (t : Spokes J a b c d e₀) :
    Spokes (shiftPorts J) b c d e₀ a :=
  ⟨t.bc,t.cd,t.de,t.ea,t.ab,⟨[-b-c,-c-d,-d-e₀],-e₀-a,rfl,t.rim⟩⟩

lemma move_empty (h : ¬∃ i, adjacent5 J i) : ¬∃ i, adjacent5 (shiftPorts J) i := by
  rintro ⟨i,k⟩
  exact h ⟨nxt i,(shift_register J i (nxt i)).mp k⟩

lemma gate_of_three : ∀ a b c : Digit, a ≠ b → b ≠ c → a ≠ c → -a-b = c := by decide

lemma one_spoke (t : Spokes J a b c d e₀) (s : SymmetricPorts J)
    (h : ¬∃ i, adjacent5 J i) : a = c ∨ a = d := by
  by_contra k
  obtain ⟨j,l⟩ := not_or.mp k
  have v := gate_of_three _ _ _ t.ab t.bc j
  have x := gate_of_three _ _ _ j t.bc.symm t.ab
  have y := gate_of_three _ _ _ j t.cd l
  obtain rfl : b = d := x.symm.trans y
  have z := gate_of_three _ _ _ t.ab t.de t.ea.symm
  obtain rfl : c = e₀ := v.symm.trans z
  have r := t.rim
  rw [v,gate_of_three _ _ _ t.bc (Ne.symm j) t.ab.symm,
    gate_of_three _ _ _ t.bc.symm t.ab.symm (Ne.symm j),
    gate_of_three _ _ _ (Ne.symm j) t.ab t.bc.symm] at r
  obtain ⟨σ,w,u,o⟩ := rename_two (c:=0) (d:=2) t.ab (by decide)
  have g := s w r
  have r₀ : σ c = 1 := by rw [←v,w.gate,u,o]; rfl
  rw [List.map_cons,List.map_cons,List.map_cons,List.map_singleton,r₀,u,o] at g
  exact h ⟨4,g⟩

end Canopy

end Xinghan.Plane
