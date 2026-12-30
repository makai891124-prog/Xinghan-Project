import RimProbeWheelBoth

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

def directedAcross (R : V → V → Prop) (x : V) (S : Finset V) (B : ℕ → V → Hue) :=
  ∑ e ∈ (S ×ˢ S).filter (fun e => omitAt R x e.1 e.2), acrossCount B e.1 e.2

def transferCount (R : V → V → Prop) (x : V) (S : Finset V) (B : ℕ → V → Hue) :=
  directedAcross R x S B / 2

def wireScore (B : ℕ → V → Hue) (N : ℕ) (u : Fin d → V) (s : Bool × Fin d) :=
  if s.1 then pitchCost B N (u s.2) else echoCost B N (u s.2) (u (s.2+1))

lemma wireScore.sum (B : ℕ → V → Hue) (N : ℕ) (u : Fin d → V) :
    (∑ s : Bool × Bool × Fin d, wireScore B N u s.2) =
      2*(pitchTotal B N u + echoTotal B N u) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,wireScore,ite_true,
    Bool.false_eq_true,ite_false,pitchTotal,echoTotal,two_mul]

lemma FullFan.wire_edges (h : FullFan R a u) (k : 3 ≤ d) (z : a ≠ x)
    (l : ∀ i, u i ≠ x) (s : Bool × Fin d) :
    omitAt R x (fanWire a u s).1 (fanWire a u s).2 := by
  rcases s with ⟨_|_,i⟩
  · exact ⟨l i,l _,h.next_any (by omega) i⟩
  exact ⟨z,l i,h.spoke i⟩

lemma FullFan.wire_mem (h : FullFan R a u) (p : CriticalNet R S) (k : 3 ≤ d)
    (z : a ≠ x) (l : ∀ i, u i ≠ x) (s : Bool × Bool × Fin d) :
    bothDirs a u s ∈ (S ×ˢ S).filter (fun e => omitAt R x e.1 e.2) := by
  have m := h.wire_edges k z l s.2
  have e : omitAt R x (bothDirs a u s).1 (bothDirs a u s).2 := by
    unfold bothDirs
    split_ifs
    · exact ⟨m.2.1,m.1,p.simple.back _ _ m.2.2⟩
    exact m
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (p.names _ _ e.2.2),e⟩
end Frontier

end Xinghan.Plane
