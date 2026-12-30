import RimProbeNoPetals

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}

/-- The two new half edges created by splitting one corner off a node orbit. -/
def cornerE (G : Hypermap D) : D ⊕ Bool → D ⊕ Bool
  | .inl i => .inl (G.edge i)
  | .inr b => .inr (!b)

def cornerN (G : Hypermap D) (x : D) : D ⊕ Bool → D ⊕ Bool
  | .inl i => if i = G.node x then .inr true
    else if G.node i = x then .inr false else .inl (G.node i)
  | .inr true => .inl x
  | .inr false => .inl (G.node (G.node x))

def cornerF (G : Hypermap D) (x : D) : D ⊕ Bool → D ⊕ Bool
  | .inl i => if G.node (G.face i) = x then .inr true
    else if G.face i = G.node x then .inr false else .inl (G.face i)
  | .inr true => .inl (G.face (G.edge x))
  | .inr false => .inl (G.node x)

lemma corner_key (n : G.node (G.node x) ≠ x) (v : D ⊕ Bool) :
    cornerN G x (cornerF G x (cornerE G v)) = v := by
  cases v with
  | inl i =>
    rw [cornerE,cornerF,G.edgeK]
    by_cases a : i = x
    · rw [ite_eq_left a,cornerN,a]
    rw [ite_eq_right a]
    by_cases b : G.face (G.edge i) = G.node x
    · rw [ite_eq_left b,cornerN,← b,G.edgeK]
    rw [ite_eq_right b,cornerN,ite_eq_right b,G.edgeK,ite_eq_right a]
  | inr b =>
    cases b
    · have h : G.face (G.edge x) ≠ G.node x := fun e =>
        n ((congrArg G.node e.symm).trans (G.edgeK _))
      change cornerN _ _ (.inl (G.face (G.edge x))) = _
      rw [cornerN,ite_eq_right h,G.edgeK,ite_eq_left rfl]
    · change cornerN _ _ (.inl (G.node x)) = _
      rw [cornerN,ite_eq_left rfl]

def cornerMap (n : G.node (G.node x) ≠ x) : Hypermap (D ⊕ Bool) :=
  ⟨cornerE G,cornerN G x,cornerF G x,corner_key n⟩

end Frontier

end Xinghan.Plane
