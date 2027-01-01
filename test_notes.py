import unittest

from vCardTra import format_vcf, parse_vcard


class NoteTest(unittest.TestCase):
    def test_literal_backslash_before_n_is_not_a_newline(self):
        contact = parse_vcard(r"NOTE:C:\\notes\\new\nnext\, item\; end")
        self.assertEqual(contact["notes"], ["C:\\notes\\new\nnext, item; end"])

    def test_export_and_reimport(self):
        text = "C:\\notes\nNorth, South; West"
        for version in ("3.0", "4.0"):
            with self.subTest(version=version):
                raw, _ = format_vcf({"notes": [text], "label": text}, version)
                self.assertIn(r"NOTE:C:\\notes\nNorth\, South\; West", raw)
                contact = parse_vcard(raw)
                self.assertEqual(contact["notes"], [text])
                self.assertEqual(contact["label"], text)
