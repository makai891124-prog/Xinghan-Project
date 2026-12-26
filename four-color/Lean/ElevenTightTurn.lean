import ElevenTightPorts

/-!
# 两份受阻记录中的第四级

若一个旧第四级点保留第 3、4 时刻标记，则接在它旁边的第四级点也保留。
第五级点失去命中，不能保留。第四级保留集合的外缘只剩第三级，
由六级势取等可排除外缘上任何一条边。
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
open Xinghan.Ten (stamp Time Stamp Across)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)} {u z w y : V}

def Setup.stillFour (P : Setup G v x l f c) (σ : Bits G v x l c) (i : K G v x l c) (u : V) :=
  P.heightSix σ i u = 4 ∧ (stamp (P.history σ u) 3 ↔ stamp (P.history (toggleAt i σ) u) 3)

theorem Setup.mid_34 (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (e : P.collar i a b) (h4 : 4 ≤ P.heightSix σ i a) :
    (stamp (P.history σ a) 3 ∨ stamp (P.history σ a) 4) ∧
    (stamp (P.history (toggleAt i σ) a) 3 ∨ stamp (P.history (toggleAt i σ) a) 4) := by
  have h : stamp (P.history σ a) 3 ∨ stamp (P.history σ a) 4 := by
    simp only [Setup.heightSix,sixLevel] at h4
    grind only
  exact ⟨h, (P.mid_bit ht e).mpr (by rw [← P.half_mask hs ht]; exact (P.mid_bit hs e).mp h)⟩

theorem Setup.still_edge (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (e : P.collar i a b) (ha : P.stillFour σ i a) (hb : 4 ≤ P.heightSix σ i b) :
    P.stillFour σ i b := by
  obtain ⟨ka,same⟩ := ha
  obtain ⟨au,av⟩ := P.mid_34 hs ht e (by omega)
  obtain ⟨bu,bv⟩ := P.mid_34 hs ht (P.collar_symm e) hb
  have pair (r : Bits G v x l c) (h : P.live r)
      (u : stamp (P.history r a) 3 ∨ stamp (P.history r a) 4)
      (v : stamp (P.history r b) 3 ∨ stamp (P.history r b) 4) :
      stamp (P.history r b) 3 ↔ ¬ stamp (P.history r a) 3 := by
    have h3 := (P.collar_pair h e).1 3
    have h4 := (P.collar_pair h e).1 4
    grind only
  have s := (pair σ hs au bu).trans ((not_congr same).trans (pair _ ht av bv).symm)
  refine ⟨?_,s⟩
  have dual : stamp (P.history σ b) 3 → P.dualHit σ i b := by
    have on (r : Bits G v x l c) (h : P.live r) (b3 : stamp (P.history r b) 3)
        (off : ¬ stamp (P.history r b) 0) : runHit G v x f (P.start r) 0 b :=
      (P.opening h (P.collar_symm e)).1.mpr
        ⟨off,fun k => ((P.collar_clock h (P.collar_symm e)).sparse 1 k).2 b3⟩
    intro b3
    have off : ¬ stamp (P.history σ b) 0 := by
      intro b0
      simp [Setup.heightSix,sixLevel,b0,b3] at hb
    have fixed : P.start σ b = P.start (toggleAt i σ) b := by
      obtain ⟨y,my,_⟩ := e.2.2.2
      have mi := P.bc_iff.mpr ⟨y,my⟩
      exact byContradiction fun n => e.2.1 (P.bc_member mi
        ((P.single_source (i := i) (fun _ h => (ReturnOrder.set_off _ _ h).symm)
          (by simp [ReturnOrder.set_at]) b).mp n))
    exact ⟨on _ hs b3 off,on _ ht (s.mp b3)
      (fun k => off ((P.initial_d hs).mpr (fixed.trans ((P.initial_d ht).mp k))))⟩
  simp only [Setup.heightSix,sixLevel] at hb ⊢
  grind only

theorem Setup.still_step (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (e : P.collar i a b) (ha : P.stillFour σ i a) (hb : ¬ P.stillFour σ i b)
    (h : -1 ≤ P.jumpSix σ i a b ∧ P.jumpSix σ i a b ≤ 1) :
    P.jumpSix σ i a b = -1 := by
  have r := P.height_range σ i b
  have hi : ¬ 4 ≤ P.heightSix σ i b := fun k => hb (P.still_edge hs ht e ha k)
  change -1 ≤ 6 * P.flow σ a b + P.heightSix σ i b - P.heightSix σ i a ∧
      6 * P.flow σ a b + P.heightSix σ i b - P.heightSix σ i a ≤ 1 at h
  change 6 * P.flow σ a b + P.heightSix σ i b - P.heightSix σ i a = -1
  have := ha.1
  omega

theorem nonnegative_edge {L : List (Ten.Edge V)} {ψ : V → Int}
    (bound : ∀ a b, (a,b) ∈ L → ψ a ≤ ψ b) (zero : lineSum (fun a b => ψ b - ψ a) L = 0)
    (edge : (u,z) ∈ L) : ψ u = ψ z := by
  have lower (l : List (Ten.Edge V)) (sub : l ⊆ L) :
      0 ≤ lineSum (fun a b => ψ b - ψ a) l ∧
      ((u,z) ∈ l → ψ z - ψ u ≤ lineSum (fun a b => ψ b - ψ a) l) := by
    induction l with
    | nil => simp [lineSum]
    | cons e l ih =>
      obtain ⟨a,b⟩ := e
      have h := bound _ _ (sub List.mem_cons_self)
      have t := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [line_cons]
      refine ⟨by omega,fun g => ?_⟩
      rcases List.mem_cons.mp g with e|g
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        omega
      have := t.2 g
      omega
  have k := (lower _ (fun _ m => m)).2 edge
  have := bound _ _ edge
  omega

theorem Setup.still_closed (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8)
    (gate : P.gateAt fs i a b) : P.stillFour σ i a ↔ P.stillFour σ i b := by
  obtain ⟨n,t,c,_⟩ := P.oct_single hs ht surface links op nz small
  have tight : 6 * (P.net fs σ i / 10).natAbs + 2 * P.dualCount fs σ i =
      ((fs.flatMap (P.collarAt i)).length : Int) := by omega
  have go : P.out σ i ≠ σ i := fun eq => nz (P.net_zero fs eq)
  let ψ u := if P.stillFour σ i u then (if 0 < P.net fs σ i then (1 : Int) else -1) else 0
  have mono : ∀ u z, (u,z) ∈ fs.flatMap (P.collarAt i) → ψ u ≤ ψ z := by
    intro u z m
    have sat := P.six_saturation hs ht surface op nz tight m
    have e := P.mem_collar surface m
    have k := P.jumpSix_bound hs ht go surface op m
    have l : 0 ≤ P.gateLoad σ i u z := Int.add_nonneg (unit_nonneg _) (unit_nonneg _)
    have rev : P.jumpSix σ i z u = -P.jumpSix σ i u z := by unfold Setup.jumpSix Setup.flow; omega
    by_cases hu : P.stillFour σ i u <;> by_cases hz : P.stillFour σ i z
    · simp [ψ,hu,hz]
    · have step := P.still_step hs ht e hu hz (by omega)
      have neg : ¬ 0 < P.net fs σ i := by omega
      simp [ψ,hu,hz,neg]
    · have step := P.still_step hs ht (P.collar_symm e) hz hu (by omega)
      have pos : 0 < P.net fs σ i := by omega
      simp [ψ,hu,hz,pos]
    · simp [ψ,hu,hz]
  have h : ψ a = ψ b := by
    rcases gate with m|m
    · exact nonnegative_edge mono (P.collar_gradient hs surface i ψ) m
    · exact (nonnegative_edge mono (P.collar_gradient hs surface i ψ) m).symm
  unfold ψ at h
  grind only

theorem Setup.oct_turn (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8) :
    ∃ u a b, P.gateAt fs i u a ∧ P.gateAt fs i u b ∧
      (∀ t, stamp (P.history σ u) t ↔ t = 1 ∨ t = 7) ∧
      (∀ t, stamp (P.history σ a) t ↔ t = 0 ∨ t = 3 ∨ t = 6) ∧
      (∀ t, stamp (P.history σ b) t ↔ t = 0 ∨ t = 4) ∧
      stamp (P.history (toggleAt i σ) b) 3 := by
  obtain ⟨u,a,b,ua,ub,_,hu,ha,hb,_⟩ := P.oct_seventeen hs ht surface links op nz small
  have bu := (P.opposed_gate hs surface op ub.symm).1
  have b0 := (hb 0).mpr (.inl rfl)
  have b4 := (hb 4).mpr (.inr rfl)
  have b3 : ¬ stamp (P.history σ b) 3 := by rw [hb]; decide
  have u1 := (hu 1).mpr (.inl rfl)
  have u4 : ¬ stamp (P.history σ u) 4 := by rw [hu]; decide
  have k := (P.missed_levels hs (P.collar_symm bu)).2.1.mpr ⟨u1,u4⟩
  have g : P.heightSix σ i b = 4 := by simp [Setup.heightSix,sixLevel,b0,b3,b4]
  refine ⟨u,a,b,ua,ub,hu,ha,hb,byContradiction fun no => ?_⟩
  have j := (P.still_closed hs ht surface links op nz small ub).mpr ⟨g,iff_of_false b3 no⟩
  have := j.1
  omega

end Xinghan.Joint
