import ThirteenSurgeryFan

/-! 同一三角形相对两侧的接线收缩以后，保留一条避开三角形的路就会违反平面性。 -/

namespace Xinghan.Joint.Surgery

open Xinghan.Joint.Stream Pulse Shore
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

theorem tripod.wall (p : tripod G A a x y z) (q : tripod G B b x y z)
    (pl : Planar G) (xy : G.edge x y) (yz : G.edge y z) (zx : G.edge z x)
    (d : separateSets A B) (w : Walk G.edge (avoid3 x y z) a b) : False := by
  obtain ⟨H,S,f,m,ax,ay,az⟩ := pack_arms p.ax p.ay p.az
  have dis (i) (k : B i) : ¬S i := fun l => d i (m _ l) k
  have sx := mt (m x) p.nx
  have sy := mt (m y) p.ny
  have sz := mt (m z) p.nz
  obtain ⟨I,T,g,n,bx,by₀,bz⟩ := pack_arms
    (outside_arm q.ax f sx dis) (outside_arm q.ay f sy dis) (outside_arm q.az f sz dis)
  have tx := mt (n x) q.nx
  have ty := mt (n y) q.ny
  have tz := mt (n z) q.nz
  have na : ¬T a := fun k => d a (m _ f.root) (n _ k)
  have ab : a ≠ b := fun e => na (e.symm ▸ g.root)
  have ka := (reverse_walk w).ends
  have kb := w.ends
  have ix : z ≠ x := fun e => G.irr _ (e ▸ zx)
  have iy : z ≠ y := fun e => G.irr _ (e ▸ yz)
  have w₀ := reverse_walk (from_fold (reverse_walk (from_fold w f (dis _ (n _ g.root)))) g na)
  exact three_paths_forbidden (fun L t => pl L (f.minor.trans (g.minor.trans t)))
    (g.outer _ _ tx ty (f.outer _ _ sx sy xy))
    (I.symm (g.outer _ _ na tx (ax p.nx))) (I.symm (bx q.nx))
    (g.outer _ _ tx tz (f.outer _ _ sx sz (G.symm zx)))
    (I.symm (g.outer _ _ na ty (ay p.ny))) (I.symm (by₀ q.ny))
    (g.outer _ _ ty tz (f.outer _ _ sy sz yz)) ab ka.2.2 kb.2.2 w₀
    (.step (.start ⟨kb.1,kb.2.1,Ne.symm ab⟩) (.inl (bz q.nz)) ⟨ix,iy,Ne.symm ka.2.2⟩)
    (.step (.start ⟨ka.1,ka.2.1,ab⟩)
      (.inl (g.outer _ _ na tz (az p.nz))) ⟨ix,iy,Ne.symm kb.2.2⟩)

theorem legs.triangle_blocks (p : legs G A x a b) (q : legs G B y a b)
    (g : legs G K z a b) (pl : Planar G) (xy : G.edge x y) (yz : G.edge y z)
    (zx : G.edge z x) (ab : a ≠ b) (d : separateSets A B) (f : separateSets A K)
    (r : separateSets B K) (w : Walk G.edge (avoid3 x y z) a b) : False :=
  (fan.tri p q g d f r).wall (fan.tri p.flip q.flip g.flip d f r) pl xy yz zx
    (fan.disjoint p q g pl xy yz zx ab d f r) w
end Xinghan.Joint.Surgery
