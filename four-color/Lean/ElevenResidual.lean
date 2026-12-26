import ElevenDirection

/-! 同时固定短位后，在剩余方向中寻找必须由两种相反初值共同支持的奇数障碍。 -/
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

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

open Xinghan.ReturnOrder (Frozen)
variable {ρ : Bits G v x l c}

def Setup.reduced (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (ρ σ : Bits G v x l c) :=
  Frozen P.bc ρ σ ∧ ∀ i ∈ P.bc, (fs.flatMap (P.collarAt i)).length ≤ 8 →
    σ i = P.silence fs ρ i

theorem Setup.reduced_odd (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (red : P.reduced fs ρ σ) :
    (∀ i ∈ P.bc, (fs.flatMap (P.collarAt i)).length ≤ 8 → P.net fs σ i = 0) ∧
    ∃ i, 10 ≤ (fs.flatMap (P.collarAt i)).length ∧
      P.oddRecord fs σ i ∧ P.reduced fs ρ (toggleAt i σ) := by
  have all : ∀ τ, P.live τ := fun τ => byContradiction fun h => bad (P.wins (P.exit_of_dead h))
  have zero := fun i m h =>
    P.silence_zero surface links m h red.1 (red.2 i m h) (all σ) (all _)
  obtain ⟨i,r⟩ := P.odd_everywhere bad surface links σ
  have ⟨m,_,⟨k,h⟩,⟨n,t,b⟩,_⟩ := r
  have long : 10 ≤ (fs.flatMap (P.collarAt i)).length := by
    have := zero i m
    omega
  refine ⟨zero,i,long,r,?_,?_⟩
  · intro j off
    have ne : j ≠ i := fun e => off (e.symm ▸ m)
    exact (ReturnOrder.set_off _ _ ne).trans (red.1 _ off)
  · intro j mj short
    have ne : j ≠ i := by rintro rfl; omega
    exact (ReturnOrder.set_off _ _ ne).trans (red.2 _ mj short)

def Setup.atSign (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (ρ : Bits G v x l c) (i : K G v x l c) (b : Bool) :=
  ∃ σ, P.reduced fs ρ σ ∧ σ i = b ∧ P.oddRecord fs σ i

theorem Setup.both_directions (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (ρ : Bits G v x l c) :
    ∃ i ∈ P.bc, 10 ≤ (fs.flatMap (P.collarAt i)).length ∧ ∀ b, P.atSign fs ρ i b := by
  let σ := fun i => if i ∈ P.bc ∧ 10 ≤ (fs.flatMap (P.collarAt i)).length
    then decide (P.atSign fs ρ i false) else P.silence fs ρ i
  have red : P.reduced fs ρ σ := by
    constructor
    · intro i off
      unfold σ
      rw [ite_eq_right (fun t => off t.1)]
      exact (P.silence_fixed fs ρ).1 _ off
    · intro i _ small
      exact ite_eq_right (fun t => by omega)
  obtain ⟨_,i,long,record,_⟩ := P.reduced_odd bad surface links red
  refine ⟨i,record.1,long,?_⟩
  have eq : σ i = decide (P.atSign fs ρ i false) := ite_eq_left ⟨record.1,long⟩
  have on : σ i = true := by
    cases k : σ i with
    | true => rfl
    | false => exact (of_decide_eq_false (eq.symm.trans k) ⟨σ,red,k,record⟩).elim
  intro b
  cases b
  · exact of_decide_eq_true (eq.symm.trans on)
  · exact ⟨σ,red,on,record⟩

/-- 每个长位只需保护一种初值。不同长位可以选不同的初值。 -/
theorem Setup.sign_double (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (safe : ∀ i ∈ P.bc, 10 ≤ (fs.flatMap (P.collarAt i)).length →
      ∃ b : Bool, ∀ σ, P.reduced fs ρ σ → σ i = b → P.live σ → P.live (toggleAt i σ) →
        P.roadEscape σ i ∧ (¬ P.fiveCuts σ i ∨ ∃ y, P.owner y = some i ∧ ¬ P.rSide y)) :
    DoubleUse G v := by
  apply byContradiction
  intro bad
  have all : ∀ τ, P.live τ := fun τ => byContradiction fun h => bad (P.wins (P.exit_of_dead h))
  obtain ⟨i,m,long,pair⟩ := P.both_directions bad surface links ρ
  obtain ⟨b,good⟩ := safe i m long
  obtain ⟨σ,red,k,_,_,_,_,alt⟩ := pair b
  obtain ⟨escape,no⟩ := good σ red k (all _) (all _)
  rcases alt with ⟨_,_,roads,_⟩|⟨_,_,_,cuts,side⟩
  · exact P.miss_cut (all _) (all _) escape roads
  · rcases no with n|⟨y,my,off⟩
    · exact n cuts
    · exact off (side y my)

def Setup.longMove (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (ρ σ τ : Bits G v x l c) :=
  P.reduced fs ρ σ ∧ P.reduced fs ρ τ ∧ ∃ i,
    10 ≤ (fs.flatMap (P.collarAt i)).length ∧ P.oddRecord fs σ i ∧ τ = toggleAt i σ

theorem Setup.move_triangle (P : Setup G v x l f c) {ξ : Bits G v x l c}
    (s : P.longMove fs ρ σ τ) (t : P.longMove fs ρ τ ξ) (u : P.longMove fs ρ ξ σ) :
    False := by
  obtain ⟨_,_,i,_,_,rfl⟩ := s
  obtain ⟨_,_,j,_,_,rfl⟩ := t
  obtain ⟨_,_,k,_,_,h⟩ := u
  have atI := congrFun h i
  have atJ := congrFun h j
  have atK := congrFun h k
  by_cases ij : i = j
  · subst j
    rw [toggle_inverse] at atK
    simp [toggleAt,ReturnOrder.set_at] at atK
  by_cases ik : i = k
  · subst k
    simp [toggleAt,ReturnOrder.set,Ne.symm ij] at atJ
  simp [toggleAt,ReturnOrder.set,ij,ik] at atI

theorem Setup.long_cycle (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (ρ : Bits G v x l c) :
    (∃ σ τ, P.longMove fs ρ σ τ ∧ P.longMove fs ρ τ σ) ∨
    ∃ σ es, Travel (P.longMove fs ρ) σ σ es ∧ (es.map Prod.fst).Nodup ∧ 4 ≤ es.length := by
  apply or_iff_not_imp_left.mpr
  intro no
  let xs := (Fixed.switchCube P.keys).filter (fun σ => decide (P.reduced fs ρ σ))
  have mem (τ) : τ ∈ xs ↔ P.reduced fs ρ τ := by
    simp [xs,Fixed.cube_total P.key_mem τ]
  have ne : xs ≠ [] := by
    have m := (mem (P.silence fs ρ)).mpr ⟨(P.silence_fixed fs ρ).1,fun _ _ _ => rfl⟩
    intro k
    rw [k] at m
    contradiction
  have step : ∀ σ ∈ xs, ∃ τ ∈ xs, P.longMove fs ρ σ τ := by
    intro σ m
    have r := (mem _).mp m
    obtain ⟨_,i,h,w,t⟩ := P.reduced_odd bad surface links r
    exact ⟨_,(mem _).mpr t,r,t,i,h,w,rfl⟩
  have one : ∀ σ ∈ xs, ¬ P.longMove fs ρ σ σ := by
    rintro σ _ ⟨_,_,i,_,_,h⟩
    have := congrFun h i
    simp [toggleAt,ReturnOrder.set_at] at this
  obtain ⟨σ,_,es,t,nd,h,_⟩ := finite_travel_four xs _ ne step one
    (fun _ _ _ _ e f => no ⟨_,_,e,f⟩) (fun _ _ _ _ _ _ => P.move_triangle)
  exact ⟨σ,es,t,nd,h⟩

end Xinghan.Joint
