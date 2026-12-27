import NatRing.Ring
set_option genInjectivity false
set_option genCtorIdx false

namespace Duality
open NatRing

theorem nbeq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n+1 => nbeq_self n

theorem eq_of_nbeq {a b : Nat} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

theorem nbeq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (eq_of_nbeq e) h

theorem ne_of_lt' {a b : Nat} (h : a < b) : a ≠ b := fun e => Nat.lt_irrefl b (e ▸ h)

theorem lt_succ_cases {i n : Nat} (h : i < n + 1) : i < n ∨ i = n := by
  cases Nat.lt_or_ge i n with
  | inl h' => exact Or.inl h'
  | inr h' => exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ h) h')

theorem two_mul_succ_lt {t n : Nat} (h : t < n) : 2 * t + 1 < 2 * n := by
  show 2 * t + 1 + 1 ≤ 2 * n; exact Nat.mul_le_mul_left 2 h

theorem two_mul_lt {t n : Nat} (h : t < n) : 2 * t < 2 * n :=
  Nat.lt_trans (Nat.lt_succ_self _) (two_mul_succ_lt h)

theorem ff_ne_tt {P : Prop} (h : false = true) : P := Bool.noConfusion h

theorem band_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact ff_ne_tt h
  | true => rfl

theorem band_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact ff_ne_tt h
  | true => exact h

theorem band_i {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

theorem bnot_t {a : Bool} (h : (!a) = true) : a = false := by
  cases a with
  | false => rfl
  | true => exact absurd h (by decide)

theorem bnot_t' {a : Bool} (h : (!a) = false) : a = true := by
  cases a with
  | false => exact ff_ne_tt h.symm
  | true => rfl

theorem bor_cases {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | false => exact Or.inr h
  | true => exact Or.inl rfl

theorem bor_l {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl

theorem bor_r {a b : Bool} (h : b = true) : (a || b) = true := by
  cases a with
  | false => exact h
  | true => rfl

theorem bfalse_ne {a : Bool} (h : a = false) : a ≠ true := fun e => by rw [h] at e; exact absurd e (by decide)

def allN (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => allN p n && p n

theorem allN_spec {p : Nat → Bool} : ∀ {n : Nat}, allN p n = true → ∀ i, i < n → p i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n+1, h, i, hi => by
    cases lt_succ_cases hi with
    | inl h' => exact allN_spec (band_l h) i h'
    | inr h' => rw [h']; exact band_r h

def anyN (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => anyN p n || p n

theorem anyN_spec {p : Nat → Bool} : ∀ {n : Nat}, anyN p n = true → ∃ i, i < n ∧ p i = true
  | 0, h => ff_ne_tt h
  | n+1, h => by
    cases bor_cases h with
    | inl h' =>
      obtain ⟨i, hi, hp⟩ := anyN_spec h'
      exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
    | inr h' => exact ⟨n, Nat.lt_succ_self n, h'⟩

def allL {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: l => p a && allL p l

theorem allL_spec {α : Type} {p : α → Bool} : ∀ {l : List α}, allL p l = true → ∀ x, x ∈ l → p x = true
  | [], _, _, hx => nomatch hx
  | a :: l, h, x, hx => by
    cases hx with
    | head => exact band_l h
    | tail _ hx' => exact allL_spec (band_r h) x hx'

def anyL {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | a :: l => p a || anyL p l

theorem anyL_spec {α : Type} {p : α → Bool} : ∀ {l : List α}, anyL p l = true → ∃ x, x ∈ l ∧ p x = true
  | [], h => ff_ne_tt h
  | a :: l, h => by
    cases bor_cases h with
    | inl h' => exact ⟨a, List.Mem.head _, h'⟩
    | inr h' =>
      obtain ⟨x, hx, hp⟩ := anyL_spec h'
      exact ⟨x, List.Mem.tail _ hx, hp⟩

theorem anyL_of_mem {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α}, x ∈ l → p x = true → anyL p l = true
  | [], _, hx, _ => nomatch hx
  | a :: l, x, hx, hp => by
    cases hx with
    | head => exact bor_l hp
    | tail _ hx' => exact bor_r (anyL_of_mem hx' hp)

def b2n : Bool → Nat
  | true => 1
  | false => 0

def cnt (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => cnt p n + b2n (p n)

def nsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => nsum f n + f n

theorem nsum_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) → nsum f n = nsum g n
  | 0, _ => rfl
  | n+1, h => by
    show nsum f n + f n = nsum g n + g n
    rw [nsum_congr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem nsum_le {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i ≤ g i) → nsum f n ≤ nsum g n
  | 0, _ => Nat.le_refl 0
  | n+1, h => Nat.add_le_add (nsum_le (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem nsum_add (f g : Nat → Nat) : ∀ n, nsum (fun i => f i + g i) n = nsum f n + nsum g n
  | 0 => rfl
  | n+1 => by
    show nsum (fun i => f i + g i) n + (f n + g n) = nsum f n + f n + (nsum g n + g n)
    rw [nsum_add f g n, Nat.add_add_add_comm]

theorem nsum_split (f : Nat → Nat) (a : Nat) : ∀ b, nsum f (a + b) = nsum f a + nsum (fun i => f (a + i)) b
  | 0 => rfl
  | b+1 => by
    show nsum f (a + b) + f (a + b) = nsum f a + (nsum (fun i => f (a + i)) b + f (a + b))
    rw [nsum_split f a b, Nat.add_assoc]

theorem nsum_head (f : Nat → Nat) : ∀ n, nsum f (n+1) = f 0 + nsum (fun i => f (i+1)) n
  | 0 => by show 0 + f 0 = f 0 + 0; rw [Nat.zero_add]; rfl
  | n+1 => by
    show nsum f (n+1) + f (n+1) = f 0 + (nsum (fun i => f (i+1)) n + f (n+1))
    rw [nsum_head f n, Nat.add_assoc]

theorem nsum_pairs (f : Nat → Nat) : ∀ h, nsum f (2 * h) = nsum (fun i => f (2 * i) + f (2 * i + 1)) h
  | 0 => rfl
  | h+1 => by
    show nsum f (2 * h + 1 + 1) = nsum (fun i => f (2 * i) + f (2 * i + 1)) h + (f (2 * h) + f (2 * h + 1))
    show nsum f (2 * h) + f (2 * h) + f (2 * h + 1) = _
    rw [nsum_pairs f h, Nat.add_assoc]

theorem cnt_eq_nsum (p : Nat → Bool) : ∀ n, cnt p n = nsum (fun i => b2n (p i)) n
  | 0 => rfl
  | n+1 => by show cnt p n + b2n (p n) = nsum (fun i => b2n (p i)) n + b2n (p n); rw [cnt_eq_nsum p n]

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by cases b <;> decide

theorem b2n_not (b : Bool) : b2n b + b2n (!b) = 1 := by cases b <;> rfl

theorem cnt_compl (p : Nat → Bool) : ∀ n, cnt p n + cnt (fun i => !p i) n = n
  | 0 => rfl
  | n+1 => by
    show cnt p n + b2n (p n) + (cnt (fun i => !p i) n + b2n (!p n)) = n + 1
    rw [Nat.add_add_add_comm, cnt_compl p n, b2n_not]

theorem cnt_pick (p : Nat → Bool) (k : Nat) : ∀ n, k + 1 ≤ cnt p n → ∃ t, t < n ∧ p t = true ∧ k ≤ cnt p t
  | 0, h => absurd h (Nat.not_succ_le_zero k)
  | n+1, h => by
    cases e : p n with
    | false =>
      have e2 : cnt p (n+1) = cnt p n := by show cnt p n + b2n (p n) = cnt p n; rw [e]; rfl
      rw [e2] at h
      obtain ⟨t, ht, hp, hc⟩ := cnt_pick p k n h
      exact ⟨t, Nat.lt_succ_of_lt ht, hp, hc⟩
    | true =>
      have e2 : cnt p (n+1) = cnt p n + 1 := by show cnt p n + b2n (p n) = _; rw [e]; rfl
      rw [e2] at h
      exact ⟨n, Nat.lt_succ_self n, e, Nat.le_of_succ_le_succ h⟩

theorem cnt_four (p : Nat → Bool) (n : Nat) (h : 4 ≤ cnt p n) :
    ∃ t0 t1 t2 t3, t0 < t1 ∧ t1 < t2 ∧ t2 < t3 ∧ t3 < n ∧
      p t0 = true ∧ p t1 = true ∧ p t2 = true ∧ p t3 = true := by
  obtain ⟨t3, h3, p3, c3⟩ := cnt_pick p 3 n h
  obtain ⟨t2, h2, p2, c2⟩ := cnt_pick p 2 t3 c3
  obtain ⟨t1, h1, p1, c1⟩ := cnt_pick p 1 t2 c2
  obtain ⟨t0, h0, p0, _⟩ := cnt_pick p 0 t1 c1
  exact ⟨t0, t1, t2, t3, h0, h1, h2, h3, p0, p1, p2, p3⟩

def nth {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, i+1 => nth d l i

end Duality
