import TreeFiveCurrent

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

variable {J K : List Digit → Digit → Prop} {W₀ : List Digit → Digit → ℤ}

variable {aa bb cc dd : Fin 5 → Prop} {i₀ : Fin 5}


def slideCap (L : Shape) : Shape → Shape
  | leaf => L
  | fork l r => slideCap (fork L l) r

lemma slide_cap_deg (L B : Shape) : deg (slideCap L B) = deg L + deg B := by
  induction B generalizing L with
  | leaf => rfl
  | fork _ _ _ ih => rw [slideCap,ih,deg,deg]; omega

lemma triangle_turn : ∀ a b : Digit, a ≠ b →
    b ≠ -a-b ∧ -b-(-a-b) = a := by decide

lemma slide_cap_run {w₀ : List Digit} (k : Run (slideCap L B) w₀ a) :
    ∃ p q d, w₀ = p ++ q ∧ Run L p d ∧ Run B (q ++ [a]) d := by
  induction B generalizing L w₀ with
  | leaf => exact ⟨_,[],a,(List.append_nil _).symm,k,.tip _⟩
  | fork l r _ ih =>
    obtain ⟨p,q,d,rfl,t,f⟩ := ih k
    cases t with
    | @join _ _ x y b c u v z =>
      obtain ⟨m,n⟩ := triangle_turn b c z
      have h := Run.join v f m
      rw [n,←List.append_assoc] at h
      exact ⟨x,y++q,b,List.append_assoc _ _ _,u,h⟩

def rebase : Shape → Shape
  | leaf => leaf
  | fork L R => slideCap (fork leaf L) R

lemma rebase_deg (T : Shape) : deg (rebase T) = deg T := by
  cases T with
  | leaf => rfl
  | fork => rw [rebase,slide_cap_deg,deg,deg,deg]; omega

lemma rebase_run (k : Run (rebase T) x a) :
    ∃ b y, x = b :: y ∧ Run T (y ++ [a]) b := by
  cases T with
  | leaf =>
    cases k
    exact ⟨_,[],rfl,.tip _⟩
  | fork L R =>
    obtain ⟨p,q,d,rfl,t,f⟩ := slide_cap_run (B:=R) (L:=fork leaf L) k
    cases t with
    | @join _ _ x y b c u v z =>
      cases u
      obtain ⟨m,n⟩ := triangle_turn b c z
      have h := Run.join v f m
      rw [n,←List.append_assoc] at h
      exact ⟨b,y++q,rfl,h⟩

end Canopy

end Xinghan.Plane
