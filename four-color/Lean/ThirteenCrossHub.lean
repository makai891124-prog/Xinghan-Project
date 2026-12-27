import ThirteenSignalHalf
import Closure
import Chordless

/-! 同侧边的三个异侧公共邻点。若能从外部同时接到三点，收缩后产生 K₃,₃。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

def arm (G : Graph V) (K : V → Prop) (a z : V) :=
  ∃ u, G.edge a u ∧ Walk G.edge K z u

def outside (x y a b c z : V) :=
  z ≠ x ∧ z ≠ y ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c

theorem keep_tree (path : Walk G.edge K z w)
    (fold : Folded G H A d) (sub : ∀ i, A i → K i) (start : A z) :
    ∃ (J : Graph V) (B : V → Prop), Folded G J B d ∧
      (∀ i, B i → K i) ∧ (∀ i, A i → B i) ∧ B w := by
  induction path with
  | start => exact ⟨H,A,fold,sub,fun _ => id,start⟩
  | @step u v _ edge allow ih =>
    obtain ⟨J,B,bf,inside,old,h⟩ := ih
    by_cases m : B v
    · exact ⟨J,B,bf,inside,old,m⟩
    have link := bf.front u v h m (undirect edge)
    refine ⟨_,_,bf.more link m,?_,fun i q => .inl (old i q),.inr rfl⟩
    rintro i (t|rfl)
    · exact inside _ t
    exact allow

theorem common_hub (pl : Planar G) (xy : G.edge x y)
    (xa : G.edge x a) (xb : G.edge x b) (xc : G.edge x c)
    (ya : G.edge y a) (yb : G.edge y b) (yc : G.edge y c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (away : ∀ i, K i → outside x y a b c i)
    (za : arm G K a z) (zb : arm G K b z) (zc : arm G K c z) : False := by
  obtain ⟨u,au,pa⟩ := za
  obtain ⟨v,bv,pb⟩ := zb
  obtain ⟨w,cw,pc⟩ := zc
  obtain ⟨H,S,f,su,sub⟩ := fold_walk pa
  obtain ⟨J,T,g,t,inc,tv⟩ := keep_tree pb f sub f.root
  obtain ⟨L,U,h,l,more,uw⟩ := keep_tree pc g t g.root
  have ne := away z (l z h.root)
  have nx : ¬ U x := fun p => (away _ (l _ p)).1 rfl
  have ny : ¬ U y := fun p => (away _ (l _ p)).2.1 rfl
  have na : ¬ U a := fun p => (away _ (l _ p)).2.2.1 rfl
  have nb : ¬ U b := fun p => (away _ (l _ p)).2.2.2.1 rfl
  have nc : ¬ U c := fun p => (away _ (l _ p)).2.2.2.2 rfl
  have d : x ≠ y := by rintro rfl; exact G.irr _ xy
  apply (pl L h.minor).2
  refine ⟨[x,y,z],[a,b,c],rfl,rfl,by simp [d,ne.1.symm,ne.2.1.symm],by simp [ab,ac,bc],?_⟩
  intro i j m n
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m n
  rcases m with rfl|rfl|rfl <;> rcases n with rfl|rfl|rfl
  · exact h.outer _ _ nx na xa
  · exact h.outer _ _ nx nb xb
  · exact h.outer _ _ nx nc xc
  · exact h.outer _ _ ny na ya
  · exact h.outer _ _ ny nb yb
  · exact h.outer _ _ ny nc yc
  · exact h.front _ _ (more _ (inc _ su)) na (G.symm au)
  · exact h.front _ _ (more _ tv) nb (G.symm bv)
  exact h.front _ _ uw nc (G.symm cw)

end Xinghan.Joint.Crossing
