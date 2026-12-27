import ThirteenCrossBound

/-! 补回轮心。五个三角形迫使各根势差共享同一个轮心值。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

open Xinghan.Shadow (Seat Ink next raw Chart)
open Xinghan.Shadow.Seat
open Xinghan.Fixed (Wheel Good)
open Xinghan.Kempe (Color Link Two)
open Xinghan.BitFiber (mask)
variable {Y : Seat → V} {f : Ink → Color} {d₁ d₂ : V → Color}

theorem center_or (wheel : Wheel G v Y) (e : G.edge v a) : ∃ i, a = Y i := by
  have t := (wheel.rim.2 a).mpr e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with t|t|t|t|t
  · exact ⟨p,t⟩
  · exact ⟨q,t⟩
  · exact ⟨r,t⟩
  · exact ⟨.s,t⟩
  exact ⟨.t,t⟩

theorem tr_center (wheel : Wheel G v Y) (fill : triangular (cut G v)) :
    triangular G := by
  intro W k c
  obtain ⟨ψ,u⟩ := fill W k (fun _ _ _ ij jl li => c _ _ _ ij.1 jl.1 li.1)
  let m (i : Seat) := ψ (Y i) - W v (Y i)
  have same (i) : m (next i) = m i := by
    have t := c _ _ _ (wheel.spoke i) (wheel.ring i) (G.symm (wheel.spoke (next i)))
    rw [k _ v] at t
    have y := u _ _ (wheel.edge i)
    unfold m
    omega
  have constant (i) : m i = m p := by
    have a : m q = m p := same p
    have b : m r = m q := same q
    have d : m .s = m r := same r
    have f : m .t = m .s := same .s
    cases i <;> grind only
  refine ⟨fun a => if a = v then m p else ψ a,?_⟩
  intro a b ab
  by_cases e : a = v
  · subst a
    obtain ⟨i,rfl⟩ := center_or wheel ab
    have ni := (wheel.edge i).2.1
    simp only [ite_eq_left,ite_eq_right ni]
    have t := constant i
    unfold m at *
    omega
  by_cases f : b = v
  · subst b
    obtain ⟨i,rfl⟩ := center_or wheel (G.symm ab)
    simp only [ite_eq_left,ite_eq_right e]
    have t := constant i
    have g := k v (Y i)
    unfold m at *
    omega
  simpa only [ite_eq_right e,ite_eq_right f] using u _ _ ⟨ab,e,f⟩

theorem supp_center (wheel : Wheel G v Y) (sup : Supports (cut G v) s) (off : v ∉ s) :
    Supports G (v :: s) := by
  have m (a) (e : G.edge v a) : a ∈ s := by
    obtain ⟨i,rfl⟩ := center_or wheel e
    exact (sup.2 _ _ (wheel.edge i)).1
  refine ⟨List.nodup_cons.mpr ⟨off,sup.1⟩,?_⟩
  intro a b e
  by_cases u : a = v
  · subst a
    exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ (m _ e)⟩
  by_cases w : b = v
  · subst b
    exact ⟨List.mem_cons_of_mem _ (m _ (G.symm e)),List.mem_cons_self⟩
  obtain ⟨a₀,b₀⟩ := sup.2 _ _ ⟨e,u,w⟩
  exact ⟨List.mem_cons_of_mem _ a₀,List.mem_cons_of_mem _ b₀⟩

end Xinghan.Joint.Crossing
