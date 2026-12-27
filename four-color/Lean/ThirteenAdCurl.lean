import ThirteenAdMatch

/-! 沿边取一次值。在控制位附近用反读，唯一差额落在对边上。 -/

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

variable {θ : Bool}

variable (run : AdRun P Q j p₀ q₀)


noncomputable def AdRun.patch (a b : V) : Int :=
  if P.onBit j a ∨ P.onBit j b then run.edge true a b else run.edge false a b

noncomputable def AdRun.signedOpposite (t : Face V) : Int :=
  if P.onBit j t.2.2 then run.jump t.1 t.2.1 else 0

theorem AdRun.patch_skew (a b : V) : run.patch a b = -run.patch b a := by
  unfold patch
  split <;> split <;> first | exact run.skew _ _ _ | grind only

theorem AdRun.patch_rim : lineSum run.patch (border x) = 2 := by
  have off (a : Seat) : ¬P.onBit j (x a) := by
    unfold Panel.onBit
    rw [tag_pin _ _ (show lanePin x l _ from .inr ⟨a,rfl⟩)]
    simp
  have e (a b : Seat) : run.patch (x a) (x b) = P.sector Q (x a) (x b) := by
    simp only [patch,off,or_self,ite_false,edge,run.view_off (off a),run.view_off (off b)]
    rfl
  simpa only [lineSum,border,List.map_cons,List.map_nil,e] using
    P.sector_rim Q (P.all_live_of_bad run.bad (fun _ => false))
      (Q.all_live_of_bad run.bad (fun _ => false))

theorem AdRun.patch_edge (ab : (cut G v).edge a b) (bd : (cut G v).edge b d)
    (da : (cut G v).edge d a) (m : P.touches j (a,b,d)) :
    run.patch a b = run.edge true a b + run.signedOpposite (a,b,d) := by
  unfold patch
  split
  next k =>
    have no : ¬P.loosePair a b := fun l => k.elim (P.loose_off run.relation l.1)
      (P.loose_off run.relation l.2)
    simp [signedOpposite,jump,no]
  next k =>
    have q := (m.resolve_left (not_or.mp k).1).resolve_left (not_or.mp k).2
    have ha := (P.on_ad_adjacent run.relation q da).resolve_left (not_or.mp k).1
    have hb := (P.on_ad_adjacent run.relation q ((cut G v).symm bd)).resolve_left (not_or.mp k).2
    simp only [signedOpposite,ite_eq_left q,run.jump_on_bc ab ha hb]
    omega

theorem AdRun.patch_face (ab : (cut G v).edge a b) (bd : (cut G v).edge b d)
    (da : (cut G v).edge d a) :
    run.patch a b + run.patch b d + run.patch d a =
    ((rotateThree (a,b,d)).map run.signedOpposite).sum := by
  by_cases h : P.touches j (a,b,d)
  · obtain ⟨m,n,o⟩ := run.all_three ab bd da h
    have k := run.flat m n o ab bd da
    have l : P.touches j (b,d,a) := by unfold Panel.touches at *; grind only
    have q : P.touches j (d,a,b) := by unfold Panel.touches at *; grind only
    rw [run.patch_edge ab bd da h,run.patch_edge bd da ab l,run.patch_edge da ab bd q]
    simp only [rotateThree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  simp only [Panel.touches,not_or] at h
  simp [patch,rotateThree,signedOpposite,h.1,h.2.1,h.2.2]
  exact run.flat (θ := false) h.1 h.2.1 h.2.2 ab bd da

end Xinghan.Joint
