import TwelveRoot

/-! 一份半程的每条 BD 路都要遇到另一份半程的两个 AC 根区。 -/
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


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)
open Xinghan.Reduction (reverse_walk)

theorem Setup.half_nc (P : Setup G v x l f c) :
    Kempe.Noncrossing (cut G v).edge (x p) (x q) (x s) (x t) := by
  have a := P.wheel.view p
  have nd := a.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨_,pr,ps,_⟩,⟨_,qs,qt⟩,⟨_,rt⟩,_⟩ := nd
  exact Reduction.five_noncrossing P.wheel.planar (a.spoke p) (a.spoke q) (a.spoke r)
    (a.spoke s) (a.spoke t) (a.ring p) (a.ring q) (a.ring r) (a.ring s) (a.ring t)
    pr ps qs qt rt

theorem root_support {E : V → V → Prop} {T R : V → Prop}
    (path : Walk E T a b) (sub : ∀ u, Walk E T a u → R u) : Walk E R a b := by
  induction path with
  | start h => exact .start (sub _ (.start h))
  | step k e h ih => exact ih.step e (sub _ (k.step e h))

def Setup.acHalf (P : Setup G v x l f c) (σ : Bits G v x l c) (o : Seat) (u : V) :=
  Link (cut G v).edge (P.half σ) (f A) (f C) (x o) u

theorem Setup.ac_apart (P : Setup G v x l f c) (hs : P.live σ)
    (left : P.acHalf σ p y) (right : P.acHalf σ s z) :
    y ≠ z ∧ ¬ (cut G v).edge y z := by
  have sep := Fixed.jam_separates P.wheel (Twin.chart_of_same P.chart (P.half_valid hs).2)
    (hs.2 0 (by decide))
  constructor
  · rintro rfl
    exact sep (left.append (reverse_walk right))
  · exact fun yz => sep ((left.step (.inl yz) right.ends).append (reverse_walk right))

theorem Setup.ac_bd_ne (P : Setup G v x l f c) {d : V → Color}
    (ac : Two d (f A) (f C) u) (bd : Two d (f B) (f D) u) : False := by
  rcases ac with h|h <;> rcases bd with b|b <;>
    exact nomatch P.chart.separate (h.symm.trans b)

theorem Setup.root_cross (P : Setup G v x l f c)
    {j k : Seat} (sides : (j = p ∧ k = s) ∨ (j = s ∧ k = p))
    {U R : V → Prop}
    (ac : Walk (cut G v).edge (fun a => U a ∧ Two (P.half τ) (f A) (f C) a) (x j) y)
    (stop : P.acHalf σ k y)
    (bd : Walk (cut G v).edge (fun a => R a ∧ Two (P.half σ) (f B) (f D) a) (x q) (x t)) :
    ∃ a, U a ∧ R a ∧ P.acHalf τ j a ∧ Two (P.half σ) (f B) (f D) a := by
  let T := fun u => (U u ∧ P.acHalf τ j u) ∨ Two (P.half σ) (f A) (f C) u
  have left : Walk (cut G v).edge T (x j) y :=
    root_support ac fun _ e => .inl ⟨e.ends.1,root_support e fun _ r => r.ends.2⟩
  have right : Walk (cut G v).edge T (x k) y :=
    root_support stop fun _ e => .inr e.ends
  have full : Walk (cut G v).edge T (x p) (x s) := by
    rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact left.append (reverse_walk right)
    · exact right.append (reverse_walk left)
  apply byContradiction
  intro no
  apply P.half_nc
  refine ⟨_,_,full,bd,?_⟩
  rintro a (⟨u,h⟩|h) ⟨r,b⟩
  · exact no ⟨a,u,r,h,b⟩
  · exact P.ac_bd_ne h b


def Setup.halfFree (P : Setup G v x l f c) (σ : Bits G v x l c) (u : V) :=
  ∃ k, tag (cut G v).edge (lanePin x l) (P.half σ) u = some k

theorem Setup.cross_free (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (bd : Two (P.half σ) (f B) (f D) u) (ac : Two (P.half τ) (f A) (f C) u) :
    P.halfFree σ u ∧ P.halfFree τ u ∧ P.half σ u ≠ P.half τ u := by
  have ne : P.half σ u ≠ P.half τ u := by
    intro h
    apply P.ac_bd_ne ac
    unfold Two at bd ⊢
    rw [← h]
    exact bd
  refine ⟨?_,?_,ne⟩
  · cases e : tag (cut G v).edge (lanePin x l) (P.half σ) u with
    | none => exact (ne (P.half_static hs ht e).symm).elim
    | some i => exact ⟨i,e⟩
  · cases e : tag (cut G v).edge (lanePin x l) (P.half τ) u with
    | none => exact (ne (P.half_static ht hs e)).elim
    | some i => exact ⟨i,e⟩

def Setup.encounters (P : Setup G v x l f c) (σ τ : Bits G v x l c) :=
  ∀ R : V → Prop,
    Walk (cut G v).edge (fun a => R a ∧ Two (P.half σ) (f B) (f D) a) (x q) (x t) →
    ∃ a b, R a ∧ R b ∧ a ≠ b ∧ ¬ (cut G v).edge a b ∧
      Two (P.half σ) (f B) (f D) a ∧ Two (P.half σ) (f B) (f D) b ∧
      P.acHalf τ p a ∧ P.acHalf τ s b ∧
      P.halfFree σ a ∧ P.halfFree σ b ∧ P.halfFree τ a ∧ P.halfFree τ b ∧
      P.half σ a ≠ P.half τ a ∧ P.half σ b ≠ P.half τ b

theorem Setup.two_encounters (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0) : P.encounters σ τ := by
  obtain ⟨_,es,loop,_,pos,_⟩ := P.nonzero_coil hs surface go nz
  obtain ⟨u,a,_,e,h0,h1⟩ := P.level_cross hs surface go loop (by omega) 0 (by decide) (by decide)
  obtain ⟨w,b,_,e',h5,h6⟩ := P.level_cross hs surface go loop (by omega) 5 (by decide) (by decide)
  obtain ⟨s0,p0⟩ := (P.phase_switch hs ht surface go go' same same' diff e h0 h1).2.2.2 u (.inl rfl)
  obtain ⟨s5,p5⟩ := (P.reverse_switch hs ht surface go go' same same' diff e' h5 h6).2.2.2 w (.inl rfl)
  intro R bd
  obtain ⟨m,_,rm,mp,dm⟩ := P.root_cross (U := fun _ => True) (.inl ⟨rfl,rfl⟩)
    (root_support p0 fun _ r => ⟨trivial,r.ends⟩) s0 bd
  obtain ⟨n,_,rn,ns,dn⟩ := P.root_cross (U := fun _ => True) (.inr ⟨rfl,rfl⟩)
    (root_support s5 fun _ r => ⟨trivial,r.ends⟩) p5 bd
  obtain ⟨ne,no⟩ := P.ac_apart ht mp ns
  obtain ⟨fm,gm,cm⟩ := P.cross_free hs ht dm mp.ends
  obtain ⟨fn',gn,cn⟩ := P.cross_free hs ht dn ns.ends
  exact ⟨m,n,rm,rn,ne,no,dm,dn,mp,ns,fm,fn',gm,gn,cm,cn⟩

end Xinghan.Joint
