import RimProbeWheelTick

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}
variable {N m j : ℕ} {i : Fin 5}

variable {d : ℕ} [NeZero d] {u : Fin d → V}

def fanWire (a : V) (u : Fin d → V) (k : Bool × Fin d) : V × V :=
  if k.1 then (a,u k.2) else (u k.2,u (k.2+1))

def bothDirs (a : V) (u : Fin d → V) (k : Bool × Bool × Fin d) : V × V :=
  if k.1 then (fanWire a u k.2).swap else fanWire a u k.2

lemma FullFan.wires (h : FullFan R a u) (e : ∀ i, a ≠ u i) :
    Injective (fanWire a u) := by
  rintro ⟨r,i⟩ ⟨s,j⟩
  cases r <;> cases s <;> simp [fanWire,e,fun i => (e i).symm,h.inj.eq_iff]

lemma FullFan.wires_back (h : FullFan R a u) (e : ∀ i, a ≠ u i) (k : 3 ≤ d)
    (s t : Bool × Fin d) : (fanWire a u s).swap ≠ fanWire a u t := by
  have f : (1 : Fin d)+1 ≠ 0 := by
    have p : ((1:Fin d)+1).val = 2 := by
      rw [Fin.val_add,show (1 : Fin d).val=1%d from rfl,
        Nat.mod_eq_of_lt (by omega : 1 < d),Nat.mod_eq_of_lt (by omega : 1+1 < d)]
    intro q
    rw [q] at p
    contradiction
  obtain ⟨r,i⟩ := s
  obtain ⟨s,j⟩ := t
  cases r <;> cases s <;> simp [fanWire,e,fun i => (e i).symm,h.inj.eq_iff]
  rintro rfl t
  apply f
  apply add_left_cancel (a:=i)
  rw [← add_assoc,add_zero,t.symm]

lemma FullFan.two_dirs (h : FullFan R a u) (e : ∀ i, a ≠ u i) (k : 3 ≤ d) :
    Injective (bothDirs a u) := by
  rintro ⟨r,i⟩ ⟨s,j⟩
  cases r <;> cases s <;> intro t
  · exact congrArg (fun z => (false,z)) (h.wires e t)
  · exact (h.wires_back e k j i t.symm).elim
  · exact (h.wires_back e k i j t).elim
  exact congrArg (fun z => (true,z)) (h.wires e (congrArg Prod.swap t))
end Frontier

end Xinghan.Plane
