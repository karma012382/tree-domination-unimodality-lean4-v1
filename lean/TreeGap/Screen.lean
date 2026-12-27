import TreeGap.Model
set_option genInjectivity false
set_option genCtorIdx false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace TreeGap
open Duality

def criterion (n a j : Nat) : Prop :=
  let c := 2*j-(n+1)
  let t := n+1-j
  let r := c+j-2*a
  40 ≤ n ∧ n ≤ 77 ∧ 2 ≤ a ∧ 2*a+9 ≤ n ∧ n ≤ 2*a+18 ∧
  a+2 ≤ j ∧ j < n ∧ 3 ≤ c ∧ 4 ≤ r ∧ r < 18 ∧ 3*t < r*(18-r)

theorem screenIff (n a j : Nat) : window ⟨n,a,j⟩ = true ↔ criterion n a j := by
  constructor
  · intro h
    have e0 := band_r h
    have e1 := band_l e0
    have e2 := band_l e1
    have e3 := band_l e2
    have e4 := band_l e3
    have e5 := band_l e4
    have e6 := band_l e5
    have e7 := band_l e6
    exact ⟨Nat.le_of_ble_eq_true (band_l (band_l h)),Nat.le_of_ble_eq_true (band_r (band_l h)),
      Nat.le_of_ble_eq_true (band_l e7), Nat.le_of_ble_eq_true (band_r e7),
      Nat.le_of_ble_eq_true (band_r e6), Nat.le_of_ble_eq_true (band_r e5),
      Nat.le_of_ble_eq_true (band_r e4), Nat.le_of_ble_eq_true (band_r e3),
      Nat.le_of_ble_eq_true (band_r e2), Nat.le_of_ble_eq_true (band_r e1),
      Nat.le_of_ble_eq_true (band_r e0)⟩
  · intro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
    exact band_i (band_i (Nat.ble_eq_true_of_le h1) (Nat.ble_eq_true_of_le h2))
      (band_i (band_i (band_i (band_i (band_i (band_i (band_i (band_i
        (Nat.ble_eq_true_of_le h3) (Nat.ble_eq_true_of_le h4)) (Nat.ble_eq_true_of_le h5))
        (Nat.ble_eq_true_of_le h6)) (Nat.ble_eq_true_of_le h7)) (Nat.ble_eq_true_of_le h8))
        (Nat.ble_eq_true_of_le h9)) (Nat.ble_eq_true_of_le h10)) (Nat.ble_eq_true_of_le h11))

def sweep (f : Nat → List Key) : Nat → List Key
  | 0 => []
  | i+1 => f i ++ sweep f i

theorem intoSweep {f : Nat → List Key} {v : Key} {i : Nat} (h : v ∈ f i) :
    ∀ {k : Nat}, i < k → v ∈ sweep f k
  | 0, hi => absurd hi (Nat.not_lt_zero i)
  | k+1, hi => by
    show v ∈ f k ++ sweep f k
    cases lt_succ_cases hi with
    | inl a => exact List.mem_append_right _ (intoSweep h a)
    | inr a => exact List.mem_append_left _ (a ▸ h)

def orderKeys (n : Nat) :=
  sweep (fun a =>
    bif (Nat.ble (2*a+9) n && Nat.ble n (2*a+18)) then
      sweep (fun j => bif screen n a j then [⟨n,a,j⟩] else []) n
    else []) n

def interval (lo hi : Nat) :=
  sweep (fun n => bif Nat.ble lo n then orderKeys n else []) (hi+1)

theorem covered {n a j : Nat} (h : criterion n a j) : (Key.mk n a j) ∈ interval 40 77 := by
  have s := band_r ((screenIff _ _ _).mpr h)
  obtain ⟨lb,ub,_,a1,a2,aj,jn,_⟩ := h
  unfold interval
  refine intoSweep (i := n) ?_ (Nat.lt_succ_of_le ub)
  rw [Nat.ble_eq_true_of_le lb]
  change Key.mk n a j ∈ orderKeys n
  unfold orderKeys
  refine intoSweep (i := a) ?_ (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 2) aj) jn)
  rw [Nat.ble_eq_true_of_le a1,Nat.ble_eq_true_of_le a2]
  show Key.mk n a j ∈ sweep (fun j => bif screen n a j then [⟨n,a,j⟩] else []) n
  refine intoSweep (i := j) ?_ jn
  rw [s]
  exact List.Mem.head []

def code (v : Key) := (v.n * 100 + v.a) * 100 + v.j
def descending : Nat → List Key → Bool
  | _, [] => true
  | top, v :: l => Nat.ble (code v + 1) top && descending (code v) l

theorem descendingSpec : ∀ {top : Nat} {l : List Key}, descending top l = true →
    l.Nodup ∧ ∀ v, v ∈ l → code v < top
  | _, [], _ => ⟨List.Pairwise.nil,fun _ h => nomatch h⟩
  | top, u :: l, h => by
    have a : code u < top := Nat.le_of_ble_eq_true (band_l h)
    obtain ⟨nd,b⟩ := descendingSpec (band_r h)
    refine ⟨List.Pairwise.cons (fun v hv e => ?_) nd,fun v hv => ?_⟩
    · have k := b v hv
      rw [e] at k
      exact Nat.lt_irrefl _ k
    · cases hv with
      | head => exact a
      | tail _ hv => exact Nat.lt_trans (b v hv) a

structure Slot where
  key : Key
  depth : Nat
  width : Nat
def checked : List Slot → Prop
  | [] => True
  | s :: l => solved s.key s.depth s.width ∧ checked l

theorem hit : ∀ {l : List Slot}, checked l → ∀ v, v ∈ l.map Slot.key →
    ∃ p k, solved v p k
  | [], _, _, h => nomatch h
  | s :: l, h, v, hv => by
    change solved s.key s.depth s.width ∧ checked l at h
    change v ∈ s.key :: l.map Slot.key at hv
    cases hv with
    | head => exact ⟨_,_,h.1⟩
    | tail _ h' => exact hit h.2 v h'

def howMany (p : Nat) : List Slot → Nat
  | [] => 0
  | s :: l => b2n (Nat.beq p s.depth) + howMany p l
def widths : List Slot → Nat
  | [] => 0
  | s :: l => s.width + widths l

def ledger (l : List Slot) : Prop :=
  (l.map Slot.key).length = 460 ∧ (l.map Slot.key).Nodup ∧
  (∀ n a j, Key.mk n a j ∈ l.map Slot.key ↔ criterion n a j) ∧
  checked l ∧ howMany 1 l = 262 ∧ howMany 2 l = 196 ∧ howMany 3 l = 2 ∧ widths l = 422056

theorem classify {l : List Slot} (ok : checked l) (h : l.map Slot.key = interval 40 77) :
    ∀ n a j, Key.mk n a j ∈ l.map Slot.key ↔ criterion n a j := by
  intro n a j
  constructor
  · intro e
    obtain ⟨_,_,hs⟩ := hit ok _ e
    exact (screenIff _ _ _).mp hs.1
  · intro e
    rw [h]
    exact covered e
#print axioms classify
#print axioms descendingSpec
end TreeGap
