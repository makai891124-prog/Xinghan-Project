import TwelveRoot

/-! 允许任意折返，从稳定的第一层提取连续上穿 1、2、3 的两条边。 -/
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

/-- 沿给定方向在指定的整数高度提取两条连续的上升边。 -/
theorem Setup.first_rise (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (Stable : V → Prop)
    (begin1 : ∀ {y z}, P.innerStep fs σ i y z → P.coilLevel σ y = 0 →
      P.coilLevel σ z = 1 → Stable z)
    (stretch12 : ∀ {y z}, P.innerStep fs σ i y z → P.coilLevel σ y = 1 →
      P.coilLevel σ z = 2 → (Stable y ↔ Stable z))
    {es : List (V × V)} (path : Travel (P.innerStep fs σ i) a b es)
    (r : Int) (lo : 10*r + P.coilLevel σ a ≤ 0)
    (hi : 3 ≤ 10*(r + lineSum (P.debt σ true) es) + P.coilLevel σ b) :
    ∃ p u v w t, es = p ++ (u,v) :: (v,w) :: t ∧
      Travel (P.innerStep fs σ i) a u p ∧ P.innerStep fs σ i u v ∧
      P.innerStep fs σ i v w ∧ Travel (P.innerStep fs σ i) w b t ∧
      P.coilLevel σ u = 1 ∧ P.coilLevel σ v = 2 ∧ P.coilLevel σ w = 3 ∧
      lineSum (P.debt σ true) t = r + lineSum (P.debt σ true) es ∧ Stable u := by
  suffices work : ∀ n : Nat, es.length ≤ n → 10*r + P.coilLevel σ a ≤ 1 →
      (1 ≤ 10*r + P.coilLevel σ a → Stable a) →
      ∃ p u v w t, es = p ++ (u,v) :: (v,w) :: t ∧
        Travel (P.innerStep fs σ i) a u p ∧ P.innerStep fs σ i u v ∧
        P.innerStep fs σ i v w ∧ Travel (P.innerStep fs σ i) w b t ∧
        P.coilLevel σ u = 1 ∧ P.coilLevel σ v = 2 ∧ P.coilLevel σ w = 3 ∧
        lineSum (P.debt σ true) t = r + lineSum (P.debt σ true) es ∧ Stable u from
    work _ (Nat.le_refl _) (by omega) (by intro h; omega)
  clear lo
  intro n
  induction n generalizing a es r with
  | zero =>
    intro len lo S
    cases path with
    | here => simp only [lineSum,List.map_nil,List.sum_nil] at hi; omega
    | next => simp at len
  | succ n ih =>
    intro len lo S
    cases path with
    | here => simp only [lineSum,List.map_nil,List.sum_nil] at hi; omega
    | @next a u b us e1 tail =>
      rw [line_cons] at hi ⊢
      have tick1 := P.inner_tick hs surface go e1
      simp only [List.length_cons] at len
      have ha := P.level_range σ a
      have hu := P.level_range σ u
      have U (l : 1 ≤ 10*(r + P.debt σ true a u) + P.coilLevel σ u) : Stable u := by
        by_cases h : P.coilLevel σ a = 0
        · exact begin1 e1 h (by omega)
        exact (stretch12 e1 (by omega) (by omega)).mp (S (by omega))
      by_cases H : 10*(r + P.debt σ true a u) + P.coilLevel σ u ≤ 1
      · obtain ⟨p,y,z,w,t,eq,tp,ey,ez,tw,ly,lz,lw,val,st⟩ :=
          ih tail (r + P.debt σ true a u) (by omega) (by omega) H U
        exact ⟨(a,u)::p,y,z,w,t,by rw [eq]; rfl,.next e1 tp,ey,ez,tw,ly,lz,lw,by omega,st⟩
      have ku : P.coilLevel σ u = 2 := by omega
      cases tail with
      | here => simp only [lineSum,List.map_nil,List.sum_nil] at hi; omega
      | @next _ w _ ws e2 rem =>
        rw [line_cons] at hi ⊢
        have tick2 := P.inner_tick hs surface go e2
        have hw := P.level_range σ w
        simp only [List.length_cons] at len
        by_cases D : P.coilLevel σ w = 3
        · exact ⟨[],a,u,w,ws,rfl,.here _,e1,e2,rem,by omega,ku,D,by omega,S (by omega)⟩
        obtain ⟨p,y,z,d,t,eq,tp,ey,ez,tw,ly,lz,lw,val,st⟩ :=
          ih rem 0 (by omega) (by omega) (by omega)
            (fun _ => (stretch12 (P.step_back e2) (by omega) ku).mpr (U (by omega)))
        exact ⟨(a,u)::(u,w)::p,y,z,d,t,by rw [eq]; rfl,.next e1 (.next e2 tp),
          ey,ez,tw,ly,lz,lw,by omega,st⟩

end Xinghan.Joint
