import RimProbePressure

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}
variable {a b c d : V} {x y : Hue}

def Thin (R : V → V → Prop) (a b c : V) :=
  ∃ d, ∀ v, Kempe.Adj R a v → v = b ∨ v = c ∨ v = d

lemma excluded_neighbour (q : ¬allows R a f x) :
    ∃ v, Kempe.Adj R a v ∧ f v = x := by
  by_contra t
  exact q (fun w h m => t ⟨w,h,m.symm⟩)

lemma two_blocks (l : pinnedTo (allows R a f) x) (b0 : f b ≠ x) (b3 : f b ≠ q3)
    (c0 : f c ≠ x) (c3 : f c ≠ q3) (d : x ≠ q3) : ¬ Thin R a b c := by
  rintro ⟨w,r⟩
  obtain ⟨i,e,y⟩ := excluded_neighbour l.2.1
  obtain ⟨j,m,t⟩ := excluded_neighbour l.2.2
  have u : i = w := ((r i e).resolve_left
    (fun g => b0 ((congrArg f g.symm).trans y))).resolve_left
    (fun g => c0 ((congrArg f g.symm).trans y))
  have v : j = w := ((r j m).resolve_left
    (fun g => b3 ((congrArg f g.symm).trans t))).resolve_left
    (fun g => c3 ((congrArg f g.symm).trans t))
  exact d (y.symm.trans ((congrArg f (u.trans v.symm)).trans t))

lemma blocks_left (t : f ∘ u = window q2 q2)
    (l : pinnedTo (allows R (u 2) f) q0) : ¬ Thin R (u 2) (u 1) (u 3) := by
  have a : f (u 1) = q1 := congrFun t 1
  have b : f (u 3) = q1 := congrFun t 3
  exact two_blocks l (by rw [a];decide) (by rw [a];decide)
    (by rw [b];decide) (by rw [b];decide) (by decide)

lemma blocks_right (t : f ∘ u = window q2 q2)
    (l : pinnedTo (allows R (u 5) f) q1) : ¬ Thin R (u 5) (u 0) (u 4) := by
  have a : f (u 0) = q0 := congrFun t 0
  have b : f (u 4) = q0 := congrFun t 4
  exact two_blocks l (by rw [a];decide) (by rw [a];decide)
    (by rw [b];decide) (by rw [b];decide) (by decide)

variable [Fintype V]

lemma closed_table (z : Hex R u) (k : ¬∃ l, Kempe.Proper (putTwo R u) l) :
    Patch (allEdges R) u (validRows (allEdges R)) := by
  have p : ∀ f ∈ validRows (allEdges R), Kempe.Proper R f := fun _ m => rim_rows.mp m
  exact z.to_patch p (table_stable R)
    ((law_criterion z p (table_stable R)).mpr ((double_profile z).mp k))

theorem two_thin (z : Hex R u) (d : Injective u)
    (s : Thin R (u 2) (u 1) (u 3)) (t : Thin R (u 5) (u 0) (u 4))
    (p : ∃ f : V → Hue, Kempe.Proper R f) :
    ∃ l : Bool ⊕ V → Hue, Kempe.Proper (putTwo R u) l := by
  obtain ⟨f,v⟩ := p
  by_contra k
  obtain ⟨g,m,w⟩ := negative_rest d (closed_table z k) ⟨f,rim_rows.mpr v⟩
  have a := (rest_mem.mp m).2
  rcases bad_factor w with ⟨r,_⟩|⟨_,r⟩
  · exact blocks_left a r s
  · exact blocks_right a r t

end Frontier

end Xinghan.Plane
