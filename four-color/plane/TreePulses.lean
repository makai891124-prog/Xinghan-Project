import TreeDual

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {R H Z : Shape} {F Gs Fs Ks : List Shape}
variable {u v y₁ y₂ p q e f g : List Digit} {d : Digit}

variable {h h' : List Digit → ℤ}


def pulse (s : Prop) : ℤ := if s then 1 else 0

lemma pulse_prod (s t : Prop) : pulse (s ∧ t) = pulse s * pulse t := by
  unfold pulse
  split_ifs <;> simp_all

lemma pulse_sum (s t : Prop) (j : s → t → False) :
    pulse (s ∨ t) = pulse s + pulse t := by
  unfold pulse
  split_ifs <;> simp_all

def readAt (T : Shape) (w : List Digit) (a : Digit) := pulse (Run T w a)
def forkAt (l r : Digit → ℤ) (a : Digit) :=
  l (a+1) * r (a-1) + l (a+2) * r (a-2)

lemma at_weld (e : x.length = deg l + 1) :
    x ++ y ∈ weld (reports l a) (reports r b) ↔ Run l x a ∧ Run r y b := by
  constructor
  · intro g
    obtain ⟨p,s,q,t,w⟩ := in_weld.mp g
    obtain ⟨rfl,rfl⟩ := List.append_inj w ((reports_len s).trans e.symm)
    exact ⟨reports_run s,reports_run t⟩
  rintro ⟨r,s⟩
  exact in_weld.mpr ⟨_,run_reports r,_,run_reports s,rfl⟩

lemma at_fork (e : x.length = deg l + 1) (y : List Digit) (a : Digit) :
    readAt (fork l r) (x ++ y) a = forkAt (readAt l x) (readAt r y) a := by
  have v : Run (fork l r) (x ++ y) a ↔ (x ++ y) ∈ reports (fork l r) a :=
    ⟨run_reports,reports_run⟩
  rw [readAt,v,reports,Finset.mem_union,at_weld e,at_weld e,pulse_sum,pulse_prod,pulse_prod]
  · rfl
  intro s t
  exact (show (1 : Digit) ≠ 2 by decide) (add_left_cancel (run_unique s.1 t.1))

lemma run_sign (h : Run T x a) : rowSign x = sideSign a := by
  induction h with
  | tip => simp [rowSign]
  | join _ _ n i j =>
    have t : ∀ a b, a ≠ b → sideSign a * sideSign b = sideSign (-a-b) := by decide
    rw [sign_app,i,j,t _ _ n]

lemma readAt_sign (T : Shape) (x : List Digit) (a : Digit) :
    rowSign x * readAt T x a = sideSign a * readAt T x a := by
  by_cases v : Run T x a
  · rw [run_sign v]
  simp [readAt,pulse,v]

end Canopy

end Xinghan.Plane
