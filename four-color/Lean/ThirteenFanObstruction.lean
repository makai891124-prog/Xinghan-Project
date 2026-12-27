import ThirteenFanRoad

/-! 若其余两个 A 邻点都接到与公共点相反的根，跨行横路给出禁子式。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {i₁ i₂ i₃ i₄ i₅ i₆ : V} {k₁ k₂ k₃ k₄ k₅ k₆ : V}
variable {y m n : V} {δ : Bits G v x l c}


theorem Panel.no_double_root (P : Panel G v x l f c) (all : P.allCross)
    (ht : P.live τ) (pair : P.onlyEdge σ τ u z) (k : P.fixedSix u z y d a w b e)
    (away : ¬ P.acWay σ m y) (l₁ : P.acWay σ m a) (l₂ : P.acWay σ m b) : False := by
  have nd := k.rim.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have ab : a ≠ b := nd.2.2.1.2.1
  have not_z : ¬ P.acWay σ m z :=
    fun h => away (Walk.step h (.inl k.rim.zy) (.inl (k.yA.2 σ)))
  let U := P.acWay σ m
  let T := fun o => ¬ U o ∧ o ≠ u
  have off (o) (on : U o) : o ≠ u := by
    rintro rfl
    exact P.ac_bd_disjoint (Walk.ends on) (.inl pair.1)
  have other (o) (bd : Two (P.start τ) (f B) (f D) o) : T o := by
    refine ⟨fun h => P.root_avoids_bd pair not_z h bd,?_⟩
    rintro rfl
    exact P.ac_bd_disjoint (.inr pair.2.2.1) bd
  have first := P.root_link l₁ l₂
  have bd := P.bd_join_d all ht k.wD k.dD
  have last : Walk G.edge T w d :=
    Fixed.stay_inside (road_in_graph bd) (fun o h => other o h.ends)
  have dz : T d := other d (.inr (k.dD.2 τ))
  have zz : T z := other z (.inl pair.2.2.2.1)
  have yz : T y := ⟨away,fun eq => G.irr _ (eq ▸ k.yA.1.1)⟩
  have ez : T e := other e (.inr (k.eD.2 τ))
  have zw : z ≠ w := by
    intro eq
    have same : P.start σ z = f D := eq.symm ▸ k.wD.2 σ
    exact nomatch P.chart.separate (pair.2.1.symm.trans same)
  have back : Walk G.edge (fun o => T o ∧ o ≠ w) d e :=
    (((Walk.start ⟨dz,nd.2.1.2.1⟩).step (.inr k.rim.yd.1) ⟨yz,nd.1.2.2.1⟩).step
      (.inr k.rim.zy.1) ⟨zz,zw⟩).step (.inr k.rim.ez.1) ⟨ez,Ne.symm nd.2.2.2.1.2⟩
  exact fan_cut P.wheel.planar (G.symm k.aA.1.1) (G.symm k.wD.1.1)
    (G.symm k.bA.1.1) (G.symm k.dD.1.1) k.rim.aw.1 k.rim.wb.1
    (G.symm k.rim.da.1) k.rim.be.1 ab off (fun _ t => t.2)
    (fun _ h t => t.1 h) first last back

end Xinghan.Joint
