import FourteenDirectionConeOuter

/-! 所有方向都受阻，当且仅当有三个向量严格环绕，或者四个向量构成两对相反方向。 -/

namespace Xinghan.Joint.DirectionCone

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point)
open OriginPlane (area dot norm)
variable {p q r s₀ t b u₀ : Point} {L D : List Point}

def surrounds (p q r : Point) :=
  0 < area p q ∧ 0 < area q r ∧ 0 < area r p

def axes (p q r s : Point) :=
  0 < area p q ∧ 0 < area q r ∧ 0 < area r s ∧ 0 < area s p ∧
    area p r = 0 ∧ area q s = 0

def three (L : List Point) :=
  ∃ p q r, p ∈ L ∧ q ∈ L ∧ r ∈ L ∧ surrounds p q r

def four (L : List Point) :=
  ∃ p q r s, p ∈ L ∧ q ∈ L ∧ r ∈ L ∧ s ∈ L ∧ axes p q r s

theorem large (h : ¬possible L) : ∃ p, p ∈ L ∧ p ≠ (0,0) := by
  apply Classical.byContradiction
  intro f
  apply h
  refine ⟨(1,0),by decide,fun p e => ?_⟩
  have a : p = (0,0) := Classical.byContradiction fun q => f ⟨p,e,q⟩
  simp [a,dot]

theorem extract (h : ¬possible L) : three L ∨ four L := by
  obtain ⟨p,e,w⟩ := large h
  obtain ⟨q,r,s,x,y,z,a,b,c,d⟩ := witness h w
  by_cases j : 0 < area r p
  · exact .inl ⟨p,q,r,e,x,y,a,b,j⟩
  have u : area p r = 0 := by have := skew p r; omega
  have v : 0 < area r s := by
    have f := order p q r s
    rw [u,Int.zero_mul,skew p s,Int.neg_mul] at f
    have k := Int.mul_pos d b
    by_cases t : 0 < area r s
    · exact t
    have i := Int.mul_nonneg (Int.le_of_lt a) (show 0 ≤ -area r s by omega)
    rw [Int.mul_neg] at i
    omega
  by_cases m : 0 < area q s
  · exact .inl ⟨p,q,s,e,x,z,a,m,d⟩
  by_cases n : 0 < area s q
  · exact .inl ⟨r,s,q,y,z,x,v,n,b⟩
  have o := skew s q
  exact .inr ⟨p,q,r,s,e,x,y,z,a,b,v,d,u,by omega⟩

theorem no_three (h : three L) : ¬possible L := by
  obtain ⟨p,q,r,x,y,z,a,b,c⟩ := h
  exact absent ⟨a,b,Int.le_of_lt c,c⟩ x y z z

theorem no_four (h : four L) : ¬possible L := by
  obtain ⟨p,q,r,s,x,y,z,w,a,b,_,d,u,_⟩ := h
  have t := skew r p
  exact absent ⟨a,b,by omega,d⟩ x y z w

theorem test : ¬possible L ↔ three L ∨ four L :=
  ⟨extract,fun h => h.elim no_three no_four⟩

theorem small (h : ¬possible L) :
    ∃ D : List Point, D.length ≤ 4 ∧ (∀ p, p ∈ D → p ∈ L) ∧ ¬possible D := by
  obtain ⟨p,e,w⟩ := large h
  obtain ⟨q,r,s,x,y,z,a⟩ := witness h w
  refine ⟨[p,q,r,s],by simp,?_,absent a (by simp) (by simp) (by simp) (by simp)⟩
  intro t k
  simp only [List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl|rfl <;> assumption

end Xinghan.Joint.DirectionCone
