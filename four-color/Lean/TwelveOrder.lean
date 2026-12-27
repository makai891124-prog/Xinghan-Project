import ElevenResidual

/-!
# 第五时刻所有阻挡路共用的先后关系

删去一点后，从 q 仍能走到的必经点恰好在该点之前。
定义与证明允许绕路，沿任一路观察时取首次到达的次序。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut reverse_walk)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Shadow.Seat
open Xinghan.Kempe (Color Walk Two Link)
open Xinghan.BitFiber
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e u z w y g h : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

def Setup.cutBefore (P : Setup G v x l f c) (σ : Bits G v x l c) (y z : V) :=
  Walk (cut G v).edge (fun a => a ≠ z ∧ Two (P.half σ) (f B) (f D) a) (x q) y

def Setup.cutAfter (P : Setup G v x l f c) (σ : Bits G v x l c) (y z : V) :=
  Walk (cut G v).edge (fun a => a ≠ z ∧ Two (P.half σ) (f B) (f D) a) (x t) y

theorem Setup.cut_no_join (P : Setup G v x l f c)
    (hz : P.halfCut σ z) (first : P.cutBefore σ y z) (last : P.cutAfter σ y z) :
    False :=
  hz (fun a => a ≠ z) (first.append (reverse_walk last)) rfl

/-- 从一端到 y 的任意路必有一个先到达的点。 -/
theorem walk_two_first {E : V → V → Prop} {R : V → Prop}
    (path : Walk E R a b) (ne : y ≠ z) :
    Walk E (fun k => k ≠ z ∧ R k) a y ∨ Walk E (fun k => k ≠ y ∧ R k) a z ∨
    Walk E (fun k => k ≠ y ∧ k ≠ z ∧ R k) a b := by
  induction path with
  | start h =>
    by_cases u : a = y
    · subst a; exact .inl (.start ⟨ne,h⟩)
    by_cases w : a = z
    · subst a; exact .inr (.inl (.start ⟨u,h⟩))
    exact .inr (.inr (.start ⟨u,w,h⟩))
  | @step j k p e h ih =>
    rcases ih with ok|ok|t
    · exact .inl ok
    · exact .inr (.inl ok)
    by_cases u : k = y
    · subst k
      have r := Fixed.stay_inside t (Q := fun a => a ≠ z ∧ R a) (fun _ w => w.ends.2)
      exact .inl (r.step e ⟨ne,h⟩)
    by_cases w : k = z
    · subst k
      have r := Fixed.stay_inside t (Q := fun a => a ≠ y ∧ R a) (fun _ s => ⟨s.ends.1,s.ends.2.2⟩)
      exact .inr (.inl (r.step e ⟨u,h⟩))
    exact .inr (.inr (t.step e ⟨u,w,h⟩))

theorem Setup.cut_compare (P : Setup G v x l f c) (hs : P.live σ)
    (hy : P.halfCut σ y) (_hz : P.halfCut σ z) (ne : y ≠ z) :
    P.cutBefore σ y z ∨ P.cutBefore σ z y := by
  rcases walk_two_first (P.middle_bd hs) ne with h|h|h
  · exact .inl h
  · exact .inr h
  exact (hy (fun k => k ≠ y) (Fixed.stay_inside h (fun _ w => ⟨w.ends.1,w.ends.2.2⟩)) rfl).elim

theorem Setup.cut_reverse (P : Setup G v x l f c) (hs : P.live σ)
    (hy : P.halfCut σ y) (hz : P.halfCut σ z) (h : P.cutBefore σ y z) :
    P.cutAfter σ z y := by
  rcases walk_two_first (reverse_walk (P.middle_bd hs)) h.ends.1 with k|k|k
  · exact (P.cut_no_join hz h k).elim
  · exact k
  exact (hy (fun a => a ≠ y) (Fixed.stay_inside (reverse_walk k)
    (fun _ w => ⟨w.ends.1,w.ends.2.2⟩)) rfl).elim

theorem Setup.cut_asymm (P : Setup G v x l f c) (hs : P.live σ)
    (hy : P.halfCut σ y) (hz : P.halfCut σ z)
    (h : P.cutBefore σ y z) (h' : P.cutBefore σ z y) :
    False := P.cut_no_join hy h' (P.cut_reverse hs hy hz h)

theorem Setup.cut_trans (P : Setup G v x l f c) (hs : P.live σ)
    (_hy : P.halfCut σ y) (hz : P.halfCut σ z) (hw : P.halfCut σ w)
    (h : P.cutBefore σ y z) (h' : P.cutBefore σ z w) :
    P.cutBefore σ y w := by
  apply Fixed.stay_inside h
  intro k r
  refine ⟨?_,r.ends.2⟩
  rintro rfl
  exact P.cut_asymm hs hz hw h' r

theorem Setup.cut_between (P : Setup G v x l f c) (hs : P.live σ)
    (_hy : P.halfCut σ y) (hz : P.halfCut σ z) (hw : P.halfCut σ w)
    (h : P.cutBefore σ y z) (h' : P.cutBefore σ z w) (R : V → Prop)
    (road : Walk (cut G v).edge (fun a => R a ∧ Two (P.half σ) (f B) (f D) a) y w) :
    R z := by
  apply byContradiction
  intro no
  apply P.cut_no_join hz _ (P.cut_reverse hs hz hw h')
  exact h.append (Fixed.stay_inside road (fun _ m => ⟨fun e => no (e ▸ m.ends.1),m.ends.2⟩))

theorem Setup.cut_adjacent (P : Setup G v x l f c) (hs : P.live σ)
    (_hy : P.halfCut σ y) (hz : P.halfCut σ z) (hw : P.halfCut σ w)
    (h : P.cutBefore σ y z) (h' : P.cutBefore σ z w) : ¬ (cut G v).edge y w := by
  intro e
  have back := P.cut_reverse hs hz hw h'
  exact P.cut_no_join hz (h.step (.inl e) back.ends) back

theorem Setup.cut_chain (P : Setup G v x l f c) (hs : P.live σ)
    (hy : P.halfCut σ y) (hz : P.halfCut σ z) (hw : P.halfCut σ w)
    (yz : (cut G v).edge y z) (zw : (cut G v).edge z w) (diff : y ≠ w) :
    (P.cutBefore σ y z ∧ P.cutBefore σ z w) ∨
    (P.cutBefore σ w z ∧ P.cutBefore σ z y) := by
  have ne {r s : V} (e : (cut G v).edge r s) : r ≠ s := by
    rintro rfl
    exact (cut G v).irr _ e
  rcases P.cut_compare hs hy hw diff with k|k
  · left
    constructor
    · exact (P.cut_compare hs hy hz (ne yz)).resolve_right
        (fun h => P.cut_adjacent hs hz hy hw h k zw)
    · exact (P.cut_compare hs hz hw (ne zw)).resolve_right
        (fun h => P.cut_adjacent hs hy hw hz k h yz)
  · right
    constructor
    · exact (P.cut_compare hs hw hz (ne ((cut G v).symm zw))).resolve_right
        (fun h => P.cut_adjacent hs hz hw hy h k ((cut G v).symm yz))
    · exact (P.cut_compare hs hz hy (ne ((cut G v).symm yz))).resolve_right
        (fun h => P.cut_adjacent hs hw hy hz k h ((cut G v).symm zw))

theorem Setup.cut_irrefl (P : Setup G v x l f c) (σ : Bits G v x l c) (y : V) :
    ¬ P.cutBefore σ y y := fun h => h.ends.1 rfl

/-- 层 7 和 9 若在同一枚层 8 顶点会合，任意第五时刻的 BD 路段都无法绕开这个点。 -/
theorem Setup.cut_789 (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (e : P.innerStep fs σ i y z) (e' : P.innerStep fs σ i z w)
    (l7 : P.coilLevel σ y = 7) (l8 : P.coilLevel σ z = 8) (l9 : P.coilLevel σ w = 9) :
    ((P.cutBefore σ y z ∧ P.cutBefore σ z w) ∨
      (P.cutBefore σ w z ∧ P.cutBefore σ z y)) ∧
    ∀ R : V → Prop, Walk (cut G v).edge (fun a => R a ∧ Two (P.half σ) (f B) (f D) a) y w →
      R z := by
  obtain ⟨hz,hy,_⟩ := P.forced_middle hs surface go (P.step_back e) (.inr ⟨l8,.inl l7⟩)
  obtain ⟨_,hw,_⟩ := P.forced_middle hs surface go e' (.inr ⟨l8,.inr l9⟩)
  obtain ⟨_,_,_,_,yz,_⟩ := P.inner_triangle surface e
  obtain ⟨_,_,_,_,zw,_⟩ := P.inner_triangle surface e'
  have cases' := P.cut_chain hs hy hz hw yz zw (by rintro rfl; omega)
  refine ⟨cases',?_⟩
  intro R path
  rcases cases' with ⟨a,b⟩|⟨a,b⟩
  · exact P.cut_between hs hy hz hw a b R path
  · exact P.cut_between hs hw hz hy a b R (reverse_walk path)

end Xinghan.Joint
