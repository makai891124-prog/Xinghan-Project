import ThirteenAdGradient

/-! 每个三角面的每次边出现保留本面的第三点。配对只用边表置换。 -/

namespace Xinghan.Joint

open Xinghan.Ten (Face Edge sides)
variable {V : Type}

def cornerEdge (f : Face V) : Edge V := (f.1,f.2.1)

def rotateThree (f : Face V) : List (Face V) :=
  [f,(f.2.1,f.2.2,f.1),(f.2.2,f.1,f.2.1)]

structure Joined (V : Type) where
  src : V
  dst : V
  left : V
  right : V

def Joined.both (z : Joined V) : List (Face V) :=
  [(z.src,z.dst,z.left),(z.dst,z.src,z.right)]

theorem rotate_edges (xs : List (Face V)) :
    (xs.flatMap rotateThree).map cornerEdge = xs.flatMap sides := by
  rw [List.map_flatMap]
  rfl

theorem rotate_mem {xs : List (Face V)} {a b d : V} :
    (a,b,d) ∈ xs.flatMap rotateThree ↔ CyclicFace xs a b d := by
  simp only [List.mem_flatMap,rotateThree,List.mem_cons,List.not_mem_nil,or_false,CyclicFace]
  constructor
  · rintro ⟨⟨x,y,z⟩,h,m⟩
    simp only [Prod.mk.injEq] at m
    grind only
  rintro (h|h|h)
  · exact ⟨_,h,.inl rfl⟩
  · exact ⟨_,h,.inr (.inr rfl)⟩
  exact ⟨_,h,.inr (.inl rfl)⟩

theorem pop_edge {xs : List (Face V)} {ys : List (Edge V)} {a b : V}
    (h : (xs.map cornerEdge).Perm ((a,b)::ys)) :
    ∃ d zs, xs.Perm ((a,b,d)::zs) ∧ (zs.map cornerEdge).Perm ys := by
  obtain ⟨⟨i,j,d⟩,m,k⟩ := List.mem_map.mp (h.mem_iff.mpr List.mem_cons_self)
  obtain ⟨rfl,rfl⟩ : i = a ∧ j = b := Prod.mk.inj k
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp m
  refine ⟨d,s++t,List.perm_middle,?_⟩
  have l := (List.perm_middle (l₁ := s) (l₂ := t) (a := (i,j,d))).map cornerEdge
  exact (l.symm.trans h).cons_inv

theorem pair_edges (xs : List (Face V)) (ys : List (Edge V))
    (h : (xs.map cornerEdge).Perm (ys ++ ys.map Prod.swap)) :
    ∃ zs : List (Joined V), xs.Perm (zs.flatMap Joined.both) := by
  induction ys generalizing xs with
  | nil =>
    have e : xs = [] := List.map_eq_nil_iff.mp h.eq_nil
    exact ⟨[],by subst xs; rfl⟩
  | cons e ys ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨d,l,p,q⟩ := pop_edge (ys := ys ++ (b,a)::ys.map Prod.swap) h
    obtain ⟨u,r,s,t⟩ := pop_edge (q.trans List.perm_middle)
    obtain ⟨zs,j⟩ := ih r t
    exact ⟨⟨a,b,d,u⟩::zs,p.trans (.cons _ (s.trans (.cons _ j)))⟩

end Xinghan.Joint
