"""Prepare exact Solana address queries and the pinned TWAP host library."""
from pathlib import Path
import re

from solders.pubkey import Pubkey


def key(index):
    return Pubkey.from_bytes(bytes([index]) + bytes(31))


def csv(raw):
    return ','.join(map(str, bytes(raw)))


def build_bid_reference(repo, out):
    """The only address primitive shared with Lean is the Solana PDA lookup.

    Keys in the table include the program and each seed separately. The two
    implementations must build the correct seed order and bytes themselves.
    """
    src = repo / 'twap' / 'src'
    surplus = (src / 'surplus.rs').read_text(encoding='utf8')
    ata_text = re.search(r'pub const ASSOCIATED_TOKEN_PROGRAM_ID: &str = "(.*?)";', surplus)[1]
    ata = Pubkey.from_string(ata_text)
    table = {}

    def lookup(program, *seeds):
        query = ';'.join(map(csv, (program, *seeds)))
        address, bump = Pubkey.find_program_address(list(seeds), program)
        if query in table:
            raise ValueError('duplicate TWAP PDA input')
        table[query] = f'{csv(address)}\t{bump}'
        return bytes(address)

    # Use different bumps at initialization and rotation (255 and 252).
    for program in [key(3), key(26)]:
        lookup(program, b'market-0-twap', bytes(key(4)))
    for i in range(16, 82):
        escrow = lookup(key(3), b'bid-escrow', bytes(key(i)))
        lookup(ata, escrow, bytes(key(8)), bytes(key(7)))
    (out / 'bid_addresses.tsv').write_text(
        ''.join(f'{query}\t{answer}\n' for query, answer in table.items()), encoding='utf8')

    # Drop thiserror's derive and display messages, preserving every function
    # body. The v16, defaults and reusable modules are included verbatim.
    surplus = surplus.replace('use thiserror::Error;', '').replace('Debug, Error, Eq', 'Debug, Eq')
    surplus = re.sub(r'^\s*#\[error\(".*?"\)\]\s*$', '', surplus, flags=re.M)
    (out / 'bid_surplus.rs').write_text(surplus, encoding='utf8')
    source = Path(__file__).with_name('bid_reference.rs').read_text(encoding='utf8')
    driver = out / 'bid_reference.rs'
    driver.write_text(source.replace('ATA_KEY_BYTES', csv(ata)), encoding='utf8')
    return driver
