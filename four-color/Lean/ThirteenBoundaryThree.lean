import ThirteenBoundaryPack

/-! 若同一对相邻外部块同时接到三个控制点，其中一点必须截断其余两点在分量内的路。 -/

namespace Xinghan.Joint.Shore

open Xinghan.Joint.Stream Pulse
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

def separates (G : Graph V) (J : V → Prop) (a b c : V) :=
  ¬avoids G J a b c ∨ ¬avoids G J b c a ∨ ¬avoids G J a c b

theorem three_links (pl : Planar G) (xy : G.edge x y)
    (f : ∀ i, A i → ¬J i) (g : ∀ i, B i → ¬J i) (d : ∀ i, A i → ¬B i)
    (xa : arm G A a x) (xb : arm G A b x) (xc : arm G A c x)
    (ya : arm G B a y) (yb : arm G B b y) (yc : arm G B c y)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : separates G J a b c := by
  apply Classical.byContradiction
  simp only [separates,not_or,not_not]
  rintro ⟨p,q,r⟩
  have ja := (reverse_walk p).ends.1
  have jb := p.ends.1
  have jc := q.ends.1
  obtain ⟨H,S,k,m,h₁,h₂,h₃⟩ := pack_arms xa xb xc
  have miss {i} (l : J i) : ¬S i := fun w => f _ (m i w) l
  have other (i) (w : B i) : ¬S i := fun s => d i (m i s) w
  obtain ⟨I,T,l,n,t₁,t₂,t₃⟩ := pack_arms
    (outside_arm ya k (miss ja) other) (outside_arm yb k (miss jb) other)
    (outside_arm yc k (miss jc) other)
  have off {i} (o : J i) : ¬T i := fun w => g _ (n i w) o
  have i₀ := m _ k.root
  have i₁ := n _ l.root
  have nx : ¬T x := fun w => d _ i₀ (n _ w)
  have edge : I.edge x y :=
    I.symm (l.front _ _ l.root nx (H.symm (k.front _ _ k.root (other _ i₁) xy)))
  have way {i j u} (w : avoids G J i j u) : Walk I.edge (avoid3 x y u) i j := by
    have f₀ := outside_walk w k (fun i e => miss e.1)
    have f₁ := outside_walk f₀ l (fun i e => off e.1)
    exact Fixed.stay_inside f₁ fun i t =>
      ⟨fun e => f _ (e.symm ▸ i₀) t.ends.1,fun e => g _ (e.symm ▸ i₁) t.ends.1,t.ends.2⟩
  exact three_paths_forbidden (fun L w => pl L (k.minor.trans (l.minor.trans w))) edge
    (l.outer _ _ nx (off ja) (h₁ (fun w => f _ w ja)))
    (l.outer _ _ nx (off jb) (h₂ (fun w => f _ w jb)))
    (l.outer _ _ nx (off jc) (h₃ (fun w => f _ w jc)))
    (t₁ (fun w => g _ w ja)) (t₂ (fun w => g _ w jb)) (t₃ (fun w => g _ w jc))
    ab ac bc (way p) (way q) (way r)

end Xinghan.Joint.Shore
