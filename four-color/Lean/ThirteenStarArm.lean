import ThirteenStarResult

/-! 对单边分量的任一端，顺着三角面取相邻外点。只用出现次数，不假设面表无重复。 -/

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


variable (t : StarRun P Q R j p₀ q₀)

theorem subset_perm_of_nodup {xs ys : List α} (n : xs.Nodup)
    (sub : xs ⊆ ys) (k : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have e := List.eq_nil_of_length_eq_zero k.symm
    rw [e]
  | cons a l ih =>
    have m := sub List.mem_cons_self
    obtain ⟨off,p⟩ := List.nodup_cons.mp n
    have r := List.perm_cons_erase m
    have g : l ⊆ ys.erase a := by
      intro y s
      exact (List.mem_erase_of_ne (show y ≠ a by rintro rfl; exact off s)).mpr
        (sub (List.mem_cons_of_mem _ s))
    have u := r.length_eq
    simp only [List.length_cons] at u k
    exact (List.Perm.cons a (ih p g (by omega))).trans r.symm

theorem Panel.after_side (P : Panel G v x l f c) (surf : Surface (cut G v).edge x fs)
    (p : P.onBit j u) (h : CyclicFace fs u a b) : ∃ d, CyclicFace fs u b d := by
  obtain ⟨d,m⟩ := face_of_side (P.unpinned_in surf p (cyclic_side h))
  exact ⟨d,cyclic_next (cyclic_next m)⟩

theorem edge_seen (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (a : Seen fs u) (e : (cut G v).edge u z)
    (on : P.onBit j u) : ∃ b, CyclicFace fs u z b := by
  obtain ⟨w,m|m⟩ := seen_neighbor surf links a e
  · exact P.after_side surf on (cyclic_next m)
  exact ⟨_,cyclic_next (cyclic_next m)⟩

def StarRun.arm (fs : List (Face V)) (u z : V) (D : V → Int) :=
  Surface (cut G v).edge x fs ∧ (P.star j fs).length = 12 ∧
  t.site fs u ∧ t.flip.site fs z ∧ (∃ w, CyclicFace fs u z w) ∧
  ∀ a b, CyclicFace fs u a b → (D b - D a - 2 * unitOf (P.frame b).ad) % 12 = 0

def StarRun.regular (fs : List (Face V)) (u z : V) :=
  ∃ D, t.arm fs u z D

theorem StarRun.normal_arm (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (k : t.site fs u) (r : t.flip.site fs z)
    (m : ∃ w, CyclicFace fs u z w) (g : t.scale fs u = 1) :
    t.arm fs u z (t.angle u) := by
  refine ⟨surf,len,k,r,m,fun a b e => ?_⟩
  have h := t.ring_step surf len k.1 e
  rwa [g,Int.one_mul] at h

variable {D : V → Int}

theorem StarRun.where_inner (arm : t.arm fs u z D) (h : CyclicFace fs u a b) :
    (P.frame b).ad ∨ b = z := by
  obtain ⟨surf,len,h₁,h₂,_⟩ := arm
  have e := (cut G v).symm (edges_of_cyclic surf h).2.2
  rcases P.adjacent_row t.out h₁.1.1 e with i|⟨ad,_⟩
  · have p := t.blue_step h₁.1 i e
    exact .inr (t.flip.unique_blue surf len p ⟨_,_,cyclic_next (cyclic_next h)⟩ h₂.1 h₂.2.1)
  exact .inl ad

theorem StarRun.next_on_arm (m : t.arm fs u z D) (h : CyclicFace fs u a b)
    (k : (D b - D z) % 12 ≠ 0) :
    ∃ d, CyclicFace fs u b d ∧ (P.frame d).ad ∧ (D d - D b - 2) % 12 = 0 := by
  obtain ⟨d,r⟩ := P.after_side m.1 m.2.2.1.1.1 h
  have step := m.2.2.2.2.2 _ _ r
  rcases t.where_inner m r with ad|eq
  · exact ⟨_,r,ad,by simpa [unitOf,ad] using step⟩
  subst d
  have off := t.flip.no_outer m.2.2.2.1.1
  simp [unitOf,off] at step
  omega

theorem StarRun.last_on_arm (m : t.arm fs u z D)
    (h : CyclicFace fs u a z) : (D a - D z) % 12 = 0 := by
  have r := m.2.2.2.2.2 _ _ h
  have off := t.flip.no_outer m.2.2.2.1.1
  simp [unitOf,off] at r
  omega

end Xinghan.Joint
