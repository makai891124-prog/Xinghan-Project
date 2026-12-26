import SharedDisk

/-!
# 两份短边表的端点配对

源点和终点两个多重集分别相同。在长度至多二时，
两个配对要么相同，要么交错成一个四步闭走。允许顶点和边重复。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (Edge)

theorem two_orders {u z : V} (p : [a,b].Perm [u,z]) :
    (u = a ∧ z = b) ∨ (u = b ∧ z = a) := by
  have h : u ∈ [a,b] := p.mem_iff.mpr List.mem_cons_self
  rcases List.mem_cons.mp h with h|h
  · subst u
    exact .inl ⟨rfl,(List.cons.inj (List.perm_singleton.mp ((List.perm_cons a).mp p))).1.symm⟩
  · have h := List.mem_singleton.mp h
    subst u
    have r := (List.perm_cons b).mp ((List.Perm.swap b a []).symm.trans p)
    exact .inr ⟨rfl,(List.cons.inj (List.perm_singleton.mp r)).1.symm⟩

theorem short_pairing (pos neg : List (Edge V)) (bound : pos.length ≤ 2)
    (left : (pos.map Prod.fst).Perm (neg.map Prod.fst))
    (right : (pos.map Prod.snd).Perm (neg.map Prod.snd)) :
    pos.Perm neg ∨ ∃ a b d e, (pos ++ neg.map Prod.swap).Perm [(a,b),(b,d),(d,e),(e,a)] := by
  have len : pos.length = neg.length := by simpa using left.length_eq
  match pos, neg with
  | [], [] => exact .inl (.refl _)
  | [(a,b)], [(u,z)] =>
    have p : [a].Perm [u] := left
    have q : [b].Perm [z] := right
    have x := (List.cons.inj (List.perm_singleton.mp p)).1
    have y := (List.cons.inj (List.perm_singleton.mp q)).1
    subst u z
    exact .inl (.refl _)
  | [(a,b),(d,e)], [(u,z),(w,r)] =>
    rcases two_orders (show [a,d].Perm [u,w] from left) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases two_orders (show [b,e].Perm [z,r] from right) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl (.refl _)
    · refine .inr ⟨u,r,w,z,?_⟩
      exact .cons _ ((List.Perm.cons _ (List.Perm.swap _ _ [])).trans (List.Perm.swap _ _ _))
    · refine .inr ⟨w,z,u,r,?_⟩
      exact .cons _ (List.Perm.swap _ _ _)
    · exact .inl (List.Perm.swap _ _ [])
  | [], _::_ | _::_, [] | [_], _::_::_ | _::_::_, [_]
  | _::_::_::_, _::_::_ | _::_::_, _::_::_::_ => simp only [List.length_cons,List.length_nil] at *; omega

end Xinghan.Joint
