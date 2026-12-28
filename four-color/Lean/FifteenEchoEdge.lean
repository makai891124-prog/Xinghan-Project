import FifteenClock

/-!
同一封口上的两条旧边。若要接入一条指定横档，
它们在剩余点数上的回答不同，当且仅当接入后存在一个成功的放点法。
若回答相同，两侧同时继续也分不出它们。
-/

namespace Xinghan.Marked
open Q

variable {n d : Nat} {k : Cloud n} {w x y : Points n → Q}
variable {a b : (Points n → Q) → Prop}

def tagged (w x : Points n → Q) := fun p => w p * x p

theorem common_row (eq : ∀ p, cloudAt k p = w p * (x p + y p)) :
    ∀ p, cloudAt k p = tagged w x p + tagged w y p := by
  intro p
  rw [eq,splash]
  rfl

theorem dot_exchange (g : Actual a) (h : Actual b) (r : reducedRows k)
    (eq : ∀ p, cloudAt k p = w p * (x p + y p)) :
    sameDots (tagged w x) (tagged w y) a d ↔ ¬ hitsAt k b d := by
  rw [same_dots_iff g r (common_row eq),hidden_iff h r]

theorem zip_future (g : Actual a) (h : Actual b) (r : reducedRows k)
    (eq : ∀ p, cloudAt k p = w p * (x p + y p)) :
    sameFuture (tagged w x) (tagged w y) d ↔ ¬ hitsAt k b d := by
  rw [future_iff g r (common_row eq),dot_exchange g h r eq]

theorem zip_possible (g : Actual a) (h : Actual b) (r : reducedRows k)
    (eq : ∀ p, cloudAt k p = w p * (x p + y p)) :
    hitsAt k b d ↔ ¬ sameDots (tagged w x) (tagged w y) a d := by
  rw [dot_exchange g h r eq,Classical.not_not]

theorem future_reflexive (w : Points n → Q) (d : Nat) : sameFuture w w d :=
  fun _ _ _ _ _ _ => rfl

theorem future_symmetric (p : sameFuture w x d) : sameFuture x w d :=
  fun r s t u f g => (p r s t u f g).symm

theorem future_transitive (p : sameFuture w x d) (q : sameFuture x y d) :
    sameFuture w y d :=
  fun r s t u f g => (p r s t u f g).trans (q r s t u f g)

theorem future_codes {C : Type} (code : (Points n → Q) → C)
    (sound : ∀ f g, code f = code g → sameFuture f g d)
    (g : Actual a) (distinct : ¬ sameDots w x a d) : code w ≠ code x :=
  fun e => distinct (future_now g (sound w x e))

end Xinghan.Marked
